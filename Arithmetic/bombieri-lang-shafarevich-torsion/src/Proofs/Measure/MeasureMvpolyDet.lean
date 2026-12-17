module
public import Proofs.Measure.MeasurableMeasureIntegral17
public import Proofs.NumberField.NumberFieldMvpolyMatrix11
public import Proofs.Measure.MeasureIntermediateFieldNumberField3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

theorem aux_lem_25006 (h₁ : measurableMeasureMatrixDef_2) (h₂ : measurableIntegralMatrixDef)
    (h₃ : matrixComplexDef_137) (h₄ : matrixComplexDef_124) (h₅ : auxDef_11597)
    (h₆ : auxDef_8398) : measureMvpolyMatrixDef_3 :=
  h₆ h₁ h₂ (h₅ h₃ h₄)

theorem aux_lem_13362
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → numberFieldMvpolyMatrixDef_42 g M hM)
    (h_step_20556 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → mvpolyMatrixRingHomDef g M hM)
    (hIn : auxDef_10957) (h_step_8071 : mvpolyMatrixRingHomDef_4) (h_step_40869 : matrixRingHomComplexDef_11)
    (h_step_1423 : matrixRingHomComplexDef_4) (h_step_26262 : ringHomCoprimeComplexDef) (h_step_14043 : numberFieldRingHomComplexDef)
    (h_step_39657 : coprimeDef_21) (hTS : normDef_21) (h_step_23409 : numberFieldMvpolyMatrixDef_54)
    (aux_sym_7634 : measurableMeasureMatrixDef_2) (h_step_30335 : mvpolyMatrixRingHomDef_19)
    (h_step_33833 : mvpolyMatrixRingHomDef_20) (hK : matrixDetComplexDef_5)
    (h_step_24630 : mvpolyAlgHomCoeffDef_5) (h_step_36575 : measureMvpolyMatrixDef_3) (h_step_49823 : mvpolyAlgHomDef_4) :
    numberFieldMvpolyMatrixDef_47 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hNF g
  obtain ⟨M₂, hM₂, h₂⟩ := h_step_20556 g
  obtain ⟨M₃, h_step_10582, h₃⟩ := hIn g
  obtain ⟨M₄, h_step_6531, h₄⟩ := h_step_8071 g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_step_45035 F _ _ ρ hρ => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * M₄, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₄, by ring⟩ hdvd
  have h_step_25487 : M₄ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  have hx0 : ρ (X (aux_sym_5276 hM)) ≠ 0 := by
    intro h
    have hmem : X (aux_sym_5276 hM) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h
    rw [hρ] at hmem
    exact h_step_1423 g M hM L i τ hτ hmem
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact h_step_49823 M hM L F ρ hx0
  obtain ⟨m₀, hm₀⟩ := h₁ M hM d₁ τ hτ L i y hy hζ F ρ hρ
  obtain ⟨m, -, h_step_40667, hcoeff, h_step_206⟩ := h_step_24630 g M hM L F ρ hx0 m₀
  obtain ⟨N₁, δ, b₀, -, hb₀, -, h_step_16022, -, -, h_step_7988⟩ := h₃ M hM d₃
  refine ⟨m, fun s => ?_⟩
  obtain ⟨⟨ζ, h_step_30604⟩, k, hk, aux_sym_1427⟩ := h_step_26262 M hM L i s hζ
  obtain ⟨σ, hσ⟩ := h_step_39657 g M hM k hk
  obtain ⟨φ, hφ⟩ := h_step_14043 L i s
  have h_step_18826 : φ (complexExpDef_8 M 1) = complexExpDef_8 M k := by
    rw [← h_step_30604, hφ]
    exact aux_sym_1427 ζ h_step_30604
  obtain ⟨τ', κ₁, hτ', hconst, hiff⟩ := h₂ M hM d₂ φ k hk h_step_18826 σ hσ τ hτ
  obtain ⟨hrel, hconst'⟩ := h_step_30335 g M L i s φ τ τ' σ (complexExpSumDef_5 M k) hφ hiff
  obtain ⟨aux_sym_6518, h_step_30784⟩ := hy
  have aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ' M σ (complexExpSumDef_5 M k) :=
    hρ.trans hrel
  have h_step_50472 := hconst' y aux_sym_6518 κ₁ h_step_30784 hconst
  have hε : ∀ c, ‖complexExpSumDef_5 M k c‖ = 1 := (hTS g M hM k).1
  have hd₀ := hm₀ s k hk aux_sym_1427 σ hσ τ' (κ₁ * φ aux_sym_6518) hτ' aux_sym_5181 h_step_50472
  have hfd : mvpolyMatrixDetDef_8 hM m s τ' σ (complexExpSumDef_5 M k) =
      mvpolyMatrixDetDef_8 hM m₀ s τ' σ (complexExpSumDef_5 M k) := by
    funext z
    simp only [mvpolyMatrixDetDef_8, ← h_step_40667, ← hcoeff]
  have hd : ∀ᵐ z, mvpolyMatrixDetDef_8 hM m s τ' σ (complexExpSumDef_5 M k) z =
      (κ₁ * φ aux_sym_6518) ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
    rw [hfd]
    exact hd₀
  have hκ : κ₁ * φ aux_sym_6518 ≠ 0 :=
    hK g M τ' σ (complexExpSumDef_5 M k) (s ∘ y) (κ₁ * φ aux_sym_6518) b₀ hb₀ hε (h_step_16022 τ' hτ') h_step_50472
  have hc : (κ₁ * φ aux_sym_6518) ^ 2 * (2 * Real.pi * Complex.I) ^ g ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ hκ) (pow_ne_zero _ ?_)
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · have hsep := h_step_7988 τ hτ L i y ⟨aux_sym_6518, h_step_30784⟩ F ρ hρ s τ' σ (complexExpSumDef_5 M k) hτ' hε aux_sym_5181
    have aux_sym_1561 := h_step_23409 g M hM L F ρ s τ' σ (complexExpSumDef_5 M k) m _ hτ' hε aux_sym_5181 hsep hd
    refine lt_of_lt_of_le ?_ aux_sym_1561
    have aux_sym_6395 : 0 < (τ'.map Complex.im).det := hτ'.2.det_pos
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr aux_sym_6395).ne' (pow_ne_zero _ ?_)
    exact ENNReal.coe_ne_zero.mpr (nnnorm_ne_zero_iff.mpr hc)
  · have hε0 : ∀ c, complexExpSumDef_5 M k c ≠ 0 := fun c h => by
      have h1 := hε c
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    have h_step_2631 := h_step_33833 g M L i s φ τ τ' σ (complexExpSumDef_5 M k) hε0 hφ h_step_45035 hiff
      (fun p hp hP => h₄ M hM h_step_25487 τ' hτ' p hp hP) F ρ hρ
    have hhom : ∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ := by
      intro P hP d
      rw [hρ] at hP ⊢
      exact h_step_40869 g M hg L i τ hτ P hP d
    have hle := h_step_36575 g M hM L F ρ s τ' σ (complexExpSumDef_5 M k) m _ hτ' hε aux_sym_5181 hhom h_step_2631 h_step_206 hd
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      (aux_sym_7634 g τ' M hτ').2)

theorem aux_lem_29899 (hR : numberFieldMvpolyMatrixDef_47) (hH : numberFieldMvpolyMatrixDef_48) :
    numberFieldMvpolyMatrixDef_32 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hR g
  obtain ⟨M₂, hM₂, h₂⟩ := hH g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ h_step_45035 F _ _ ρ hρ => ?_⟩
  obtain ⟨m, hm⟩ := h₁ M hM (Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd) τ hτ L i y hy hζ h_step_45035 F ρ hρ
  exact ⟨m, hm, h₂ M hM (Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd) τ hτ L i y hy hζ h_step_45035 F ρ hρ m hm⟩

end aux_sym_5167.aux_sym_6953
