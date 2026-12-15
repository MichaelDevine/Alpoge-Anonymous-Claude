module

public import Proofs.AbelianHeights.NeronSchemesCurvesNs466
import Proofs.ConvexMeasure.AbelianHeightsSumLeMatrix
import Proofs.MatrixLinear.AbelianHeightsRealisationMatrixLinearAbs
import Proofs.ConvexMeasure.AbelianHeightsConvexMeasureExists
import Proofs.ArtinGalois.AbelianHeightsRealizeMvpolyPolyEq
import Proofs.ConvexMeasure.AbelianHeightsMatrix132
import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart3
import Proofs.ConvexMeasure.AbelianHeightsRealizeMvpolyPolyEq
import Proofs.ConvexMeasure.AbelianHeightsRealisationMatrixLinearAbs
import Proofs.CoreArithmetic.AbelianHeightsNormEqMatrix
import Proofs.ArtinGalois.AbelianHeightsDiffEqMvpoly
import Proofs.WittSubspace.AbelianHeightsInfPlaceProd
import Proofs.PolynomialRings.AbelianHeightsModelPolynomialRings446

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module Height CoreArithmeticNs3868
open scoped Nat

private theorem abelian_heights_prop_of_matrix_lem_18 (h_step_hyp_59580 : AbelianHeightsNs164) (h_step_hyp_26900 : WittSubspaceIdealsNs)
    {g M : ℕ} (hM : 0 < M) {N₁ δ : ℕ} {b₀ : ℝ}
    (hN₁ : 0 < N₁) (hb₀ : 0 < b₀) (h_le_hyp_4390 : IsMatrixDetNormLePred g M b₀)
    (h_step_hyp_42394 : IsMvpolyPolyMatrixExistsPred18 g M hM) (h_step_hyp_31798 : IsMvpolyPolyMatrixLtPred16 g M hM δ)
    (h_step_hyp_9082 : IsMvpolyPolyMatrixEqPred4 g M hM) (hAlg : IsMvpolyPolyMatrixExistsPred8 g M hM)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel τ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L) (hy : IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) (h_step_hyp_50860 : IsMatrixPropPred16 L i τ M)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)
    (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ) (hnorm : IsMvpolyPolyPropPred62 hM ρ y N₁)
    (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) (hm : m.Regular2) (h_step_hyp_6248 : IsAbelianHeightsExistsPred228 m) :
    IsAbelianHeightsEqPred10 m (2 * logHeight y / finrank ℚ L + Real.log ((N₁ * δ ! ^ (6 * g) : ℕ) : ℝ) -
      Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀)) := by
  have h_step_hyp_28710 := convex_measure_eq_lem_7588
  have h_step_hyp_44440 := diff_eq_lem_64
  have h_step_hyp_30940 := convex_measure_eq_lem_2368 convex_measure_eq_lem_4018
    artin_galois_eq_lem_4254
  have h_step_hyp_20278 := schemes_curves_eq_lem_3632
  have h_step_hyp_18914 := convex_measure_eq_lem_6860
  have h_step_hyp_58062 := mvpoly_poly_exists_lem_62
  have h_step_hyp_6240 := core_arithmetic_eq_lem_11930
  have hy0 : y ≠ 0 := by
    rintro rfl
    obtain ⟨inf_place_fld_8, h_le_hyp_8596⟩ := hy
    have h0 : ∀ c, matrixDef_668 M τ c = 0 := fun c => by
      have := congrFun h_le_hyp_8596 c
      simpa using this
    have h := h_le_hyp_4390 τ hτ
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  obtain ⟨m₀, hBI, hs⟩ := hnorm
  have h_step_hyp_61424 : ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0 := by
    intro h0
    have hmem : X (IsMatrixLinearLtPred38 hM) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h0
    rw [show RingHom.ker ρ = mvpolyPolyIdealDef_176 L i τ M from hρ] at hmem
    obtain ⟨z, hz⟩ := h_step_hyp_28710 g M τ hτ (IsMatrixLinearLtPred38 hM)
    apply hz
    have := congrFun (RingHom.mem_ker.mp hmem) z
    simpa [MvPolynomial.eval₂Hom_X'] using this
  have h_step_hyp_18804 : ∀ {τ' : Matrix (Fin g) (Fin g) ℂ} {σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M}
      {ε : CoreArithmeticNs3768 g M → ℂ} {κ : ℂ} {s : L →+* ℂ}, Siegel τ' → (∀ c, ‖ε c‖ = 1) →
      (fun c => ε c * matrixDef_668 M τ' (σ c)) = κ • (s ∘ y) → κ ≠ 0 := by
    intro τ' σ ε κ s hτ' hε hκ h_le_hyp_5262
    have h0 : ∀ c, matrixDef_668 M τ' c = 0 := fun c => by
      have h := congrFun hκ (σ.symm c)
      simp only [h_le_hyp_5262, zero_smul, Pi.zero_apply, Equiv.apply_symm_apply] at h
      rcases mul_eq_zero.mp h with h' | h'
      · have := hε (σ.symm c)
        rw [h', norm_zero] at this
        exact absurd this zero_ne_one
      · exact h'
    have h := h_le_hyp_4390 τ' hτ'
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  have h_ne_zero_hyp_2014 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  obtain ⟨τ', σ, ε, κ, hτ', hε, det_exists_lem_30, hκ, h_eq_hyp_8974⟩ := hs i
  obtain ⟨a, ha, sumDef_264⟩ := h_step_hyp_20278 h_step_hyp_44440 h_step_hyp_30940 g M hM L F ρ i τ' σ ε m m₀
    (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) hτ' hε det_exists_lem_30
    (h_step_hyp_9082 τ hτ L i y hy F ρ hρ i τ' σ ε hτ' hε det_exists_lem_30)
    (h_step_hyp_42394 τ hτ L i y hy hζ h_step_hyp_50860 F ρ hρ i τ' σ ε hτ' hε det_exists_lem_30)
    (mul_ne_zero (pow_ne_zero _ (h_step_hyp_18804 hτ' hε hκ)) (pow_ne_zero _ h_ne_zero_hyp_2014)) h_eq_hyp_8974 hm
  have hN : 0 < N₁ * δ ! ^ (6 * g) := Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos _) _)
  have hb : 0 < (2 * Real.pi) ^ g * Real.sqrt b₀ :=
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀)
  have h_eq_hyp_5086 := h_step_hyp_59580 g M hM L y F ρ m m₀ a N₁ δ h_step_hyp_61424 hy0 hN₁ hBI
    (h_step_hyp_31798 τ hτ L i y hy F ρ hρ) sumDef_264 (hAlg τ hτ L i y hy h_step_hyp_50860 hζ F ρ hρ)
  refine h_step_hyp_26900 g L (mvpolyPolyDef_804 hM ρ) (CoreArithmeticNs3768 g M) m y a (N₁ * δ ! ^ (6 * g)) _
    hy0 ha hN hb hm h_step_hyp_6248 h_eq_hyp_5086 fun s => ?_
  obtain ⟨τ', σ, ε, κ, hτ', hε, det_exists_lem_30, hκ, h_eq_hyp_8974⟩ := hs s
  have h1 := h_step_hyp_44440 g M hM L F ρ s τ' σ ε m m₀ (algebraMap L _ a) hτ' hε det_exists_lem_30 sumDef_264
  have h2 := h_step_hyp_58062 g M L F ρ s τ' σ ε hτ' hε det_exists_lem_30 a
  have hc : ∀ᵐ z, mvpolyPolyDef_400 hM m s τ' σ ε z = s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
    filter_upwards [h1, h2, h_eq_hyp_8974] with z e1 e2 matrix_linear_eq_lem_9940
    rw [e1, matrix_linear_eq_lem_9940]
    change mvpolyPolyDef_1036 s τ' σ ε ρ (algebraMap L F a) z * _ = _
    rw [e2]
    ring
  have hle := h_step_hyp_18914 g M hM L F ρ s τ' σ ε m _ hτ' hε det_exists_lem_30
    (h_step_hyp_9082 τ hτ L i y hy F ρ hρ s τ' σ ε hτ' hε det_exists_lem_30) hc
  have hr := h_step_hyp_6240 g M L s τ' σ ε y a κ b₀ _ ha hb₀ hε hκ (h_le_hyp_4390 τ' hτ') (hm s).2.ne hle
  linarith

public theorem abelian_heights_eq_lem_2872 : IsLogSqrtLtPred := by
  intro h_step_hyp_59580 h_step_hyp_26900 h_step_hyp_16018 L R N δ b hIn hR hAlg g
  obtain ⟨hL, h₁⟩ := hIn g
  refine ⟨Nat.mul_pos hL (hR g),
    fun M hM h_prod_dvd_hyp_2 τ hτ K _ _ i y hy hζ h_step_hyp_50860 F _ _ ρ hρ m hm h_step_hyp_6248 => ?_⟩
  have hdvd : L g ∣ M := (dvd_mul_right _ _).trans h_prod_dvd_hyp_2
  have hrel : R g ∣ M := (dvd_mul_left _ _).trans h_prod_dvd_hyp_2
  obtain ⟨hN₁, hb₀, h_step_hyp_55808, h_le_hyp_4390, h_step_hyp_42394, h_step_hyp_31798, h_step_hyp_9082⟩ := h₁ M hM hdvd
  obtain ⟨K₁, _, _, _, i₁, hi₁, -, core_arithmetic_eq_lem_7230⟩ := h_step_hyp_55808 τ hτ K i y hy hζ h_step_hyp_50860
  have hclosed := hAlg g M hM hrel τ hτ K i y hy h_step_hyp_50860 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, ψ, h_le_hyp_12318, h_step_hyp_4944, hcomp⟩ :=
    artin_galois_eq_lem_6414 g M hM τ K i K₁ i₁ F ρ hτ hi₁ hρ h_step_hyp_50860 hclosed
  obtain ⟨m', h_step_hyp_46074, hcoeff, h_mem_hyp_368⟩ := polynomial_rings_eq_lem_5558 g K K₁ _ _ ψ hcomp m
  have hm' : m'.Regular2 := fun s => by
    rw [h_mem_hyp_368 s]
    exact hm _
  obtain ⟨hiff, h_step_hyp_8128⟩ := h_step_hyp_16018 g K K₁ _ _ ψ m m' hcomp h_step_hyp_46074 hcoeff h_mem_hyp_368
  have hy₁ : IsAbelianHeightsExistsPred10 i₁ (matrixDef_668 M τ) (algebraMap K K₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : K₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap K K₁ ζ, hζ.map_of_injective (algebraMap K K₁).injective⟩
  have key := abelian_heights_prop_of_matrix_lem_18 h_step_hyp_59580 h_step_hyp_26900 hM hN₁ hb₀ h_le_hyp_4390 h_step_hyp_42394 h_step_hyp_31798 h_step_hyp_9082
    (hAlg g M hM hrel) τ hτ K₁ i₁ _ hy₁ hζ₁ h_step_hyp_4944 F₁ ρ₁ h_le_hyp_12318 (core_arithmetic_eq_lem_7230 F₁ ρ₁ h_le_hyp_12318) m' hm'
    (hiff.mpr h_step_hyp_6248)
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hn : (0 : ℝ) < finrank K K₁ := Nat.cast_pos.mpr Module.finrank_pos
  have hH : 2 * logHeight (algebraMap K K₁ ∘ y) / finrank ℚ K₁ +
      Real.log ((N g M * (δ g M)! ^ (6 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)) =
      2 * logHeight y / finrank ℚ K + (Real.log ((N g M * (δ g M)! ^ (6 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M))) := by
    rw [log_height_log_eq_lem_4 K K₁ _ y, ← Module.finrank_mul_finrank ℚ K K₁]
    push_cast
    field_simp
    ring
  exact h_step_hyp_8128 _ (hH ▸ key)

end Arithmetic2.AbelianHeights.Neron
