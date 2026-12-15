module

public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.ConvexMeasure.ConeSubmoduleLe94
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
public import Proofs.CoreArithmetic.CoreArithmeticConeNsConeCoreArithmeticEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}

theorem convex_measure_prop_of_zmod_lem_10 {u : (towerBound → ZMod (p ^ n)) → W.M.F} (hu : Eqv u)
    (h_eq_hyp_8354 : ∀ E, MatrixLinearNs1134 E → (u E).integrable_integral_eq_of_tendsto_lem = 0) (hN : ∀ E, MatrixLinearNs1134 E → ConvexMeasureConeNs14 (u E))
    (hfix : ∀ E, MatrixLinearNs1134 E → ConvexMeasureConeNs2 E (u E)) {η : ℕ → ℝ → ℝ≥0} (hη : ConvexMeasureNs1910 n η) {ρ : ℝ≥0}
    (h_step_hyp_2368 : ∀ m μ, η m μ ≤ ρ) {δ : ℝ}
    (hshift : ∀ E D' : towerBound → ZMod (p ^ n), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E D') →
      dist (u E ⊞₂ primeZmodDef_20 S n η D') (u (fun o => E o - D' o) ⊞₂ primeZmodDef_20 S n η D') ≤ δ)
    {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) {Γ : Type} {V : towerBound → Γ} (hV : Loc V) :
    tensorLiouvilleDef_126 (u E) (IsMvpolyPolyIdealEqZeroPred12 W V) ≤ tensorLiouvilleDef_126 (primeZmodDef_20 S n η E) (IsMvpolyPolyIdealEqZeroPred12 W V) + δ * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V) := by
  clear hu h_eq_hyp_8354
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_le_hyp_11556 : DependsOn (mvpoly_poly_eq_lem_28 E V) ((I₁ ∪ I₂ : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    CombinatoricsGraphNs104.convex_measure_prop_lem_56 hI₁ hI₂
  obtain ⟨C, J, h_le_hyp_3272, hC, h_abs_le_hyp_124⟩ := disjoint_exists_lem_62 (ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_step_hyp_53434 : DependsOn C (J : Set CombinatoricsGraphNs16) := CombinatoricsGraphNs104.card_eq_lem_652 h_abs_le_hyp_124
  have h_step_hyp_32004 : Indep C (mvpoly_poly_eq_lem_28 E V) := convex_measure_prop_of_disjoint_lem_2 h_step_hyp_53434 h_le_hyp_11556 h_le_hyp_3272.symm
  have hCE : Indep C E :=
    h_step_hyp_32004.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 C) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 E V)
  have h_step_hyp_40454 : Indep C V :=
    h_step_hyp_32004.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 C) (CombinatoricsGraphNs104.inj_eq_lem_156 E V)
  have h_step_hyp_20452 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C E) := convex_measure_iff_lem_102.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, h_step_hyp_60346⟩ : ∃ A : towerBound → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
  have h_step_hyp_7626 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A E) := by
    have h := MatrixLinearNs1134.wittSubspaceDef_454 h_step_hyp_20452 (fun e => Equiv.subLeft e)
    rw [h_step_hyp_60346]
    simpa only [Equiv.subLeft_apply] using h
  have h_step_hyp_8266 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E A) := h_step_hyp_7626.swap
  have hAC : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A C) := by
    have h := MatrixLinearNs1134.matrix_linear_eq_lem_2346 h_step_hyp_20452.swap (fun c => -c)
    rw [h_step_hyp_60346]
    simpa only [sub_eq_add_neg] using h
  have hA : MatrixLinearNs1134 A := hAC.computable_eq_lem_10
  have h_step_hyp_3600 : Indep A C := hAC.mvpoly_poly_val_le_lem
  have h_step_hyp_29998 : Indep E C := hCE.symm
  have h_eq_hyp_3554 : (fun ω => E ω - A ω) = C := by
    funext ω
    rw [h_step_hyp_60346]
    exact sub_sub_cancel (E ω) (C ω)
  have h_eq_hyp_3770 : (fun ω => A ω + id (C ω)) = E := by
    funext ω
    rw [h_step_hyp_60346]
    exact sub_add_cancel (E ω) (C ω)
  have h_step_hyp_34948 := convex_measure_eq_lem_180 S hη
  have h_step_hyp_37646 : ConvexMeasureConeNs14 (primeZmodDef_20 S n η A) := h_step_hyp_34948.coreArithmeticDef_824 A hA
  have h_step_hyp_4228 : ConvexMeasureConeNs2 A (primeZmodDef_20 S n η A) := h_step_hyp_34948.eqv.polynomial_rings_exists_lem hA
  have h_step_hyp_160 : ConvexMeasureConeNs14 (primeZmodDef_20 S n η E) := h_step_hyp_34948.coreArithmeticDef_824 E hE
  have h_step_hyp_51344 : ConvexMeasureConeNs2 E (primeZmodDef_20 S n η E) := h_step_hyp_34948.eqv.polynomial_rings_exists_lem hE
  have h_step_hyp_47076 : ConvexMeasureConeNs2 V (IsMvpolyPolyIdealEqZeroPred12 W V) := convex_measure_eq_lem_6708 ⟨I₂, hI₂⟩
  have h_ne_zero_hyp_828 : ConvexMeasureConeNs14 (u C) := hN C hC
  have hfC : ConvexMeasureConeNs2 C (u C) := hfix C hC
  have h_step_hyp_51402 : ConvexMeasureConeNs2 C (ρ • IsMvpolyPolyIdealEqZeroPred12 W C) := ConvexMeasureNs506.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hC.1) ρ
  have h1 : tensorLiouvilleDef_126 (u E) (IsMvpolyPolyIdealEqZeroPred12 W V) ≤ tensorLiouvilleDef_126 (u E ⊞₂ primeZmodDef_20 S n η A) (IsMvpolyPolyIdealEqZeroPred12 W V) := by
    have hb := CoreArithmeticNs3666.convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 W V) (u E) (primeZmodDef_20 S n η A)
    have hp := core_arithmetic_lt_lem_72 S hη hA (u := IsMvpolyPolyIdealEqZeroPred12 W V) (h_step_hyp_47076.convex_measure_eq_lem_7594 ⟨I₂, hI₂⟩)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V) (u E), CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V) (primeZmodDef_20 S n η A),
      CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V)] at hb
    linarith
  have h2 : tensorLiouvilleDef_126 (u E ⊞₂ primeZmodDef_20 S n η A) (IsMvpolyPolyIdealEqZeroPred12 W V) ≤
      tensorLiouvilleDef_126 (u C ⊞₂ primeZmodDef_20 S n η A) (IsMvpolyPolyIdealEqZeroPred12 W V) + δ * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V) := by
    have hd := hshift E A h_step_hyp_8266
    rw [h_eq_hyp_3554] at hd
    have hl := CoreArithmeticNs3666.convex_measure_le_lem_66 (IsMvpolyPolyIdealEqZeroPred12 W V) (u E ⊞₂ primeZmodDef_20 S n η A) (u C ⊞₂ primeZmodDef_20 S n η A)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V), CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 W V))
    linarith
  have h0 : tensorLiouvilleDef_126 (ρ • IsMvpolyPolyIdealEqZeroPred12 W C) (IsMvpolyPolyIdealEqZeroPred12 W V) = 0 :=
    convex_measure_eq_zero_lem_192 h_step_hyp_40454 (ConvexMeasureConeNs14.smul (convex_measure_eq_lem_3042 hC.1) ρ) h_step_hyp_51402 h_step_hyp_47076
  have h3 : tensorLiouvilleDef_126 (u C ⊞₂ primeZmodDef_20 S n η A) (IsMvpolyPolyIdealEqZeroPred12 W V) ≤
      tensorLiouvilleDef_126 ((u C ⊞₂ primeZmodDef_20 S n η A) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) (IsMvpolyPolyIdealEqZeroPred12 W V) := by
    have hb := CoreArithmeticNs3666.convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 W V) (u C ⊞₂ primeZmodDef_20 S n η A) (ρ • IsMvpolyPolyIdealEqZeroPred12 W C)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V) (u C ⊞₂ primeZmodDef_20 S n η A), CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V) (ρ • IsMvpolyPolyIdealEqZeroPred12 W C),
      CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V)] at hb
    linarith
  have e1 : (u C ⊞₂ primeZmodDef_20 S n η A) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C = u C ⊞₂ (primeZmodDef_20 S n η A ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 (u C) (primeZmodDef_20 S n η A), ← (convex_measure_eq_lem_3186 h_step_hyp_3600 h_step_hyp_37646 h_step_hyp_4228 hfC h_step_hyp_51402).2]
    exact ConvexMeasureNs506.convex_measure_eq_lem_6716 h_step_hyp_3600 h_step_hyp_37646 h_step_hyp_4228 hfC h_step_hyp_51402
  have e2 : primeZmodDef_20 S n η A ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C = primeZmodDef_20 S n η E ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C := by
    have h := convex_measure_eq_of_zmod_lem_312 S id hη (fun μ _ => h_step_hyp_2368 0 μ) hA h_step_hyp_3600
    rw [h_eq_hyp_3770] at h
    exact h.symm
  have matrix_linear_eq_lem_9940 : u C ⊞₂ (primeZmodDef_20 S n η E ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) = primeZmodDef_20 S n η E ⊞₂ (u C ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) :=
    (ConvexMeasureNs506.convex_measure_eq_lem_6716 h_step_hyp_29998 h_step_hyp_160 h_step_hyp_51344 hfC h_step_hyp_51402).symm
  have h_le_hyp_9538 : IsMvpolyPolyIdealEqZeroPred12 W C = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J) :=
    (WittSubspaceNs122.Is.top h_abs_le_hyp_124).symm.trans
      (WittSubspaceNs122.Is.top ((CombinatoricsGraphNs104.convex_measure_iff_lem_158).2 (convex_measure_iff_lem_304 J)))
  have hX : ConvexMeasureConeNs14 (u C ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) := by
    have hk := ConvexMeasureConeNs26.polynomial_rings_prop_lem_2038 (W := W) (hfC.convex_measure_prop_lem_1182 h_step_hyp_53434)
    have h_step_hyp_12440 : IsConvexMeasureExistsPred128 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J)) :=
      ⟨J, (convex_measure_eq_lem_6708 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 J)).convex_measure_prop_lem_1182 (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 J)⟩
    have h := (convex_measure_prop_lem_938 (disjoint_eq_lem_36 J) ⟨convex_measure_eq_lem_3042 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 J), h_step_hyp_12440⟩
      ⟨CoreArithmeticConeNs.matrix_linear_eq_lem_8038 J, ⟨J, CoreArithmeticConeNs.matrix_linear_eq_lem_10510 J⟩⟩ h_ne_zero_hyp_828 hk ρ).1
    rw [h_le_hyp_9538]
    exact h
  have h_step_hyp_45428 : ConvexMeasureConeNs2 C (u C ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) := ConvexMeasureNs506.convex_measure_eq_lem_178 hfC h_step_hyp_51402
  have h5 : tensorLiouvilleDef_126 (primeZmodDef_20 S n η E ⊞₂ (u C ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C)) (IsMvpolyPolyIdealEqZeroPred12 W V) = tensorLiouvilleDef_126 (primeZmodDef_20 S n η E) (IsMvpolyPolyIdealEqZeroPred12 W V) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090]
    exact ConvexMeasureNs878.convex_measure_eq_lem_3396 h_step_hyp_32004 hX h_step_hyp_45428 (h_step_hyp_51344.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 E V))
      (h_step_hyp_47076.mono (CombinatoricsGraphNs104.inj_eq_lem_156 E V))
  rw [e1, e2, matrix_linear_eq_lem_9940, h5] at h3
  linarith

theorem convex_measure_le_of_zmod_lem_126 {ξ η : ℕ → ℝ → ℝ≥0} (hξ : ConvexMeasureNs1910 n ξ) (hη : ConvexMeasureNs1910 n η)
    (hle : ∀ m μ, ξ m μ ≤ η m μ) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) {Γ : Type} {V : towerBound → Γ}
    (hV : Loc V) :
    tensorLiouvilleDef_126 (primeZmodDef_20 S n ξ E) (IsMvpolyPolyIdealEqZeroPred12 W V) ≤ tensorLiouvilleDef_126 (primeZmodDef_20 S n η E) (IsMvpolyPolyIdealEqZeroPred12 W V) := by
  obtain ⟨B, hB⟩ := hη.2.1
  have hL := submodule_le_lem_94 S hξ hη (fun i μ _ => hle i μ)
  have h_step_hyp_44974 := convex_measure_eq_lem_180 S hξ
  have h := convex_measure_prop_of_zmod_lem_10 S h_step_hyp_44974.eqv (fun E' h_exp_le_hyp_114 => (h_step_hyp_44974.coreArithmeticDef_824 E' h_exp_le_hyp_114).integrable_integral_eq_of_tendsto_lem) h_step_hyp_44974.coreArithmeticDef_824
    (fun E' h_exp_le_hyp_114 => h_step_hyp_44974.eqv.polynomial_rings_exists_lem h_exp_le_hyp_114) hη hB (δ := 0) ?_ hE hV
  · simpa using h
  · intro E' D' h_le_hyp_2940
    have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => E' o - D' o) D') := by
      have h' := MatrixLinearNs1134.matrix_linear_eq_lem_2346 h_le_hyp_2940 (fun d => -d)
      simpa only [sub_eq_add_neg] using h'
    have h' := hL _ _ h_step_hyp_18170
    simp only [sub_add_cancel] at h'
    rw [h', dist_self]

end ArtinDedekindLSeries.PolynomialRingsNs50
