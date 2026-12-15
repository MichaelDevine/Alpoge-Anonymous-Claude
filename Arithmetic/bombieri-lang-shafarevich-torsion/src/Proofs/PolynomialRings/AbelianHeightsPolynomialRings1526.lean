module
public import Proofs.ConvexMeasure.AbelianHeightsMatrix904
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyMatrixPart2
public import Proofs.PolynomialRings.AbelianHeightsLogNormAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

theorem polynomial_rings_prop_lem_1526 (h₁ : IsMeasurableMatrixLtPred) (h₂ : IsDiffOnDiffContLePred)
    (h₃ : IsMatrixExistsPred176) (h₄ : IsMatrixExistsPred142) (h₅ : IsConvexMeasureEqPred206)
    (h₆ : IsConvexMeasureEqPred154) : IsMvpolyPolyMatrixLtPred14 :=
  h₆ h₁ h₂ (h₅ h₃ h₄)

theorem polynomial_rings_prop_lem_844
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → IsMvpolyPolyMatrixExistsPred110 g M hM)
    (h_step_hyp_23234 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → IsMvpolyPolyMatrixExistsPred6 g M hM)
    (hIn : IsAbelianHeightsExistsPred248) (h_step_hyp_9172 : IsMvpolyPolyMatrixExistsPred12) (h_step_hyp_46282 : IsMatrixLtPred24)
    (h_step_hyp_1640 : IsMatrixLtPred6) (h_step_hyp_29716 : IsCoprimeExistsPred22) (h_step_hyp_15928 : PolynomialRingsStruct22)
    (h_step_hyp_44922 : IsCoprimeExistsPred28) (hTS : IsNormLtPred2) (h_step_hyp_26470 : IsMvpolyPolyMatrixLtPred20)
    (cardDef_78 : IsMeasurableMatrixLtPred) (h_step_hyp_34406 : IsMvpolyPolyMatrixIffPred8)
    (h_eq_hyp_5880 : IsMvpolyPolyMatrixIffPred10) (hK : IsMatrixDetNormNeZeroPred)
    (h_card_hyp_78 : IsMvpolyPolyCoeffExistsPred28) (h_step_hyp_41426 : IsMvpolyPolyMatrixLtPred14) (h_step_hyp_56286 : IsMvpolyPolyExistsPred14) :
    IsMvpolyPolyMatrixExistsPred122 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hNF g
  obtain ⟨M₂, hM₂, h₂⟩ := h_step_hyp_23234 g
  obtain ⟨M₃, h_eq_hyp_1848, h₃⟩ := hIn g
  obtain ⟨M₄, h_eq_hyp_1144, h₄⟩ := h_step_hyp_9172 g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_step_hyp_50860 F _ _ ρ hρ => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * M₄, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₄, by ring⟩ hdvd
  have h_step_hyp_28846 : M₄ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  have hx0 : ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0 := by
    intro h
    have hmem : X (IsMatrixLinearLtPred38 hM) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h
    rw [hρ] at hmem
    exact h_step_hyp_1640 g M hM L i τ hτ hmem
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact h_step_hyp_56286 M hM L F ρ hx0
  obtain ⟨m₀, hm₀⟩ := h₁ M hM d₁ τ hτ L i y hy hζ F ρ hρ
  obtain ⟨m, -, h_step_hyp_46074, hcoeff, h_step_hyp_260⟩ := h_card_hyp_78 g M hM L F ρ hx0 m₀
  obtain ⟨N₁, δ, b₀, -, hb₀, -, h_le_hyp_4390, -, -, h_step_hyp_9082⟩ := h₃ M hM d₃
  refine ⟨m, fun s => ?_⟩
  obtain ⟨⟨ζ, h_step_hyp_34728⟩, k, hk, matrix_linear_exists_of_surj_lem⟩ := h_step_hyp_29716 M hM L i s hζ
  obtain ⟨σ, hσ⟩ := h_step_hyp_44922 g M hM k hk
  obtain ⟨φ, hφ⟩ := h_step_hyp_15928 L i s
  have h_step_hyp_21298 : φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k := by
    rw [← h_step_hyp_34728, hφ]
    exact matrix_linear_exists_of_surj_lem ζ h_step_hyp_34728
  obtain ⟨τ', κ₁, hτ', hconst, hiff⟩ := h₂ M hM d₂ φ k hk h_step_hyp_21298 σ hσ τ hτ
  obtain ⟨hrel, hconst'⟩ := h_step_hyp_34406 g M L i s φ τ τ' σ (IsSumLtPred22 M k) hφ hiff
  obtain ⟨inf_place_fld_8, h_le_hyp_8596⟩ := hy
  have det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ' M σ (IsSumLtPred22 M k) :=
    hρ.trans hrel
  have h_step_hyp_57022 := hconst' y inf_place_fld_8 κ₁ h_le_hyp_8596 hconst
  have hε : ∀ c, ‖IsSumLtPred22 M k c‖ = 1 := (hTS g M hM k).1
  have hd₀ := hm₀ s k hk matrix_linear_exists_of_surj_lem σ hσ τ' (κ₁ * φ inf_place_fld_8) hτ' det_exists_lem_30 h_step_hyp_57022
  have hfd : mvpolyPolyDef_400 hM m s τ' σ (IsSumLtPred22 M k) =
      mvpolyPolyDef_400 hM m₀ s τ' σ (IsSumLtPred22 M k) := by
    funext z
    simp only [mvpolyPolyDef_400, ← h_step_hyp_46074, ← hcoeff]
  have hd : ∀ᵐ z, mvpolyPolyDef_400 hM m s τ' σ (IsSumLtPred22 M k) z =
      (κ₁ * φ inf_place_fld_8) ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
    rw [hfd]
    exact hd₀
  have hκ : κ₁ * φ inf_place_fld_8 ≠ 0 :=
    hK g M τ' σ (IsSumLtPred22 M k) (s ∘ y) (κ₁ * φ inf_place_fld_8) b₀ hb₀ hε (h_le_hyp_4390 τ' hτ') h_step_hyp_57022
  have hc : (κ₁ * φ inf_place_fld_8) ^ 2 * (2 * Real.pi * Complex.I) ^ g ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ hκ) (pow_ne_zero _ ?_)
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · have hsep := h_step_hyp_9082 τ hτ L i y ⟨inf_place_fld_8, h_le_hyp_8596⟩ F ρ hρ s τ' σ (IsSumLtPred22 M k) hτ' hε det_exists_lem_30
    have IsSumExistsPred28 := h_step_hyp_26470 g M hM L F ρ s τ' σ (IsSumLtPred22 M k) m _ hτ' hε det_exists_lem_30 hsep hd
    refine lt_of_lt_of_le ?_ IsSumExistsPred28
    have diff_det_eq_of_matrix_lem_6 : 0 < (τ'.map Complex.im).det := hτ'.2.det_pos
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr diff_det_eq_of_matrix_lem_6).ne' (pow_ne_zero _ ?_)
    exact ENNReal.coe_ne_zero.mpr (nnnorm_ne_zero_iff.mpr hc)
  · have hε0 : ∀ c, IsSumLtPred22 M k c ≠ 0 := fun c h => by
      have h1 := hε c
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    have h_eq_hyp_410 := h_eq_hyp_5880 g M L i s φ τ τ' σ (IsSumLtPred22 M k) hε0 hφ h_step_hyp_50860 hiff
      (fun p hp hP => h₄ M hM h_step_hyp_28846 τ' hτ' p hp hP) F ρ hρ
    have hhom : ∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ := by
      intro P hP d
      rw [hρ] at hP ⊢
      exact h_step_hyp_46282 g M hg L i τ hτ P hP d
    have hle := h_step_hyp_41426 g M hM L F ρ s τ' σ (IsSumLtPred22 M k) m _ hτ' hε det_exists_lem_30 hhom h_eq_hyp_410 h_step_hyp_260 hd
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      (cardDef_78 g τ' M hτ').2)

theorem polynomial_rings_prop_lem_1798 (hR : IsMvpolyPolyMatrixExistsPred122) (hH : IsMvpolyPolyMatrixExistsPred128) :
    IsMvpolyPolyMatrixExistsPred86 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hR g
  obtain ⟨M₂, hM₂, h₂⟩ := hH g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ h_step_hyp_50860 F _ _ ρ hρ => ?_⟩
  obtain ⟨m, hm⟩ := h₁ M hM (Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd) τ hτ L i y hy hζ h_step_hyp_50860 F ρ hρ
  exact ⟨m, hm, h₂ M hM (Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd) τ hτ L i y hy hζ h_step_hyp_50860 F ρ hρ m hm⟩

end Arithmetic2.AbelianHeights
