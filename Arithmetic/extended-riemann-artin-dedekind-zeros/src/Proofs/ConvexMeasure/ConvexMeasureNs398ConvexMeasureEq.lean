module

public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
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

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

omit [W.IsDense] in
private theorem convex_measure_eq_of_zmod_lem_526 {F : towerBound → σ → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) (α : σ) :
    MatrixLinearNs1134 fun ω => F ω α :=
  ((convex_measure_iff_lem_316 (E := fun α ω => F ω α)).1 hF).1 α

theorem convex_measure_prop_of_zmod_lem_202 {s : ℕ → ℝ → ℝ≥0} (hs : ConvexMeasureNs1910 n s) {u u₀ : (towerBound → σ → ZMod (p ^ n)) → W.M.F}
    {δ δ₀ : ℝ} (hu : Eqv u) (hfix : ∀ E, MatrixLinearNs1134 E → ConvexMeasureConeNs2 E (u E))
    (hle : IsConvexMeasureLePred118 δ u fun E => ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) E)
    (h_ne_zero_hyp_810 : Eqv u₀) (hc₀ : ∀ E, MatrixLinearNs1134 E → absDef_564 (u₀ E) = 0) (hN₀ : ∀ E, MatrixLinearNs1134 E → ConvexMeasureConeNs14 (u₀ E))
    (hf₀ : ∀ E, MatrixLinearNs1134 E → ConvexMeasureConeNs2 E (u₀ E)) (hd₀ : ∀ E, MatrixLinearNs1134 E → dist (u E) (u₀ E) ≤ δ₀)
    {E : towerBound → σ → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) {Γ : Type} {V : towerBound → Γ} (hV : Loc V) :
    tensorLiouvilleDef_126 (u E) (IsMvpolyPolyIdealEqZeroPred12 W V) ≤ tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) E) (IsMvpolyPolyIdealEqZeroPred12 W V) + (δ + 3 * δ₀) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V) := by
  clear hu hfix h_ne_zero_hyp_810 hc₀
  obtain ⟨ρ, hρ⟩ := hs.2.1
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_step_hyp_3526 : DependsOn (mvpoly_poly_eq_lem_28 E V) ((I₁ ∪ I₂ : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    CombinatoricsGraphNs104.convex_measure_prop_lem_56 hI₁ hI₂
  obtain ⟨C, J, h_le_hyp_3272, hC, h_abs_le_hyp_124⟩ := disjoint_exists_lem_62 (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_step_hyp_53434 : DependsOn C (J : Set CombinatoricsGraphNs16) := CombinatoricsGraphNs104.card_eq_lem_652 h_abs_le_hyp_124
  have h_step_hyp_32004 : Indep C (mvpoly_poly_eq_lem_28 E V) := convex_measure_prop_of_disjoint_lem_2 h_step_hyp_53434 h_step_hyp_3526 h_le_hyp_3272.symm
  have hCE : Indep C E :=
    h_step_hyp_32004.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 C) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 E V)
  have h_step_hyp_40454 : Indep C V :=
    h_step_hyp_32004.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 C) (CombinatoricsGraphNs104.inj_eq_lem_156 E V)
  have h_step_hyp_20452 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C E) := convex_measure_iff_lem_102.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, h_step_hyp_60346⟩ : ∃ A : towerBound → σ → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
  have hAC : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A C) := by
    have h := MatrixLinearNs1134.matrix_linear_eq_lem_2346 h_step_hyp_20452.swap (fun c => -c)
    rw [h_step_hyp_60346]
    simpa only [sub_eq_add_neg] using h
  have hCA : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C A) := hAC.swap
  have hA : MatrixLinearNs1134 A := hAC.computable_eq_lem_10
  have h_step_hyp_3600 : Indep A C := hAC.mvpoly_poly_val_le_lem
  have h_step_hyp_29998 : Indep E C := hCE.symm
  have h_eq_hyp_3770 : (fun ω => A ω + C ω) = E := by
    funext ω
    rw [h_step_hyp_60346]
    exact sub_add_cancel (E ω) (C ω)
  have h_eq_hyp_9726 : (fun ω => C ω + A ω) = E := by
    funext ω
    rw [h_step_hyp_60346]
    exact add_sub_cancel (C ω) (E ω)
  have hB : ∀ _ : σ, ConvexMeasureNs1910 n s := fun _ => hs
  have hNB := convex_measure_eq_lem_2708 S hB
  have h_step_hyp_52192 : ConvexMeasureConeNs14 (ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A) := hNB.coreArithmeticDef_824 A hA
  have h_step_hyp_7264 : ConvexMeasureConeNs2 A (ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A) := convex_measure_eq_lem_2588 S hB hA
  have h_step_hyp_51814 : ConvexMeasureConeNs14 (ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) E) := hNB.coreArithmeticDef_824 E hE
  have h_step_hyp_47162 : ConvexMeasureConeNs2 E (ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) E) := convex_measure_eq_lem_2588 S hB hE
  have h_step_hyp_47076 : ConvexMeasureConeNs2 V (IsMvpolyPolyIdealEqZeroPred12 W V) := convex_measure_eq_lem_6708 ⟨I₂, hI₂⟩
  have h_ne_zero_hyp_828 : ConvexMeasureConeNs14 (u₀ C) := hN₀ C hC
  have hfC : ConvexMeasureConeNs2 C (u₀ C) := hf₀ C hC
  have h_step_hyp_51402 : ConvexMeasureConeNs2 C (ρ • IsMvpolyPolyIdealEqZeroPred12 W C) := ConvexMeasureNs506.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hC.1) ρ
  have hδ₀ : 0 ≤ δ₀ := dist_nonneg.trans (hd₀ C hC)
  have h_supp_subset_hyp_32 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V) := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 W V)
  have hpos : 0 ≤ tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A) (IsMvpolyPolyIdealEqZeroPred12 W V) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
    show 0 ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W V) (core_arithmetic_prop_lem_1546 Finset.univ fun α => primeZmodDef_20 S n s fun ω => A ω α)
    refine le_trans (Finset.sum_nonneg fun α _ => ?_) (abs_sum_le_lem_160 (IsMvpolyPolyIdealEqZeroPred12 W V) Finset.univ _)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
    exact core_arithmetic_lt_lem_72 S hs (convex_measure_eq_of_zmod_lem_526 hA α) (h_step_hyp_47076.convex_measure_eq_lem_7594 ⟨I₂, hI₂⟩)
  have h1 : tensorLiouvilleDef_126 (u E) (IsMvpolyPolyIdealEqZeroPred12 W V) ≤ tensorLiouvilleDef_126 (u E ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A) (IsMvpolyPolyIdealEqZeroPred12 W V) := by
    have hb := CoreArithmeticNs3666.convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 W V) (u E) (ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V) (u E), CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V) (ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A),
      CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V)] at hb
    linarith
  have h2 : tensorLiouvilleDef_126 (u E ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A) (IsMvpolyPolyIdealEqZeroPred12 W V) ≤
      tensorLiouvilleDef_126 (u C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A) (IsMvpolyPolyIdealEqZeroPred12 W V) + δ * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V) := by
    have hd : dist (u E ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A) (u C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A) ≤ δ := by
      have h := hle C A hCA
      rw [h_eq_hyp_9726] at h
      exact h
    have hl := CoreArithmeticNs3666.convex_measure_le_lem_66 (IsMvpolyPolyIdealEqZeroPred12 W V) (u E ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A)
      (u C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V), CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd h_supp_subset_hyp_32
    linarith
  have h2' : tensorLiouvilleDef_126 (u C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A) (IsMvpolyPolyIdealEqZeroPred12 W V) ≤
      tensorLiouvilleDef_126 (u₀ C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A) (IsMvpolyPolyIdealEqZeroPred12 W V) + δ₀ * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V) := by
    have hd : dist (u C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A) (u₀ C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A) ≤ δ₀ := by
      have h := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (u C) (ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A) (u₀ C) (ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A)
      rw [dist_self, add_zero] at h
      exact h.trans (hd₀ C hC)
    have hl := CoreArithmeticNs3666.convex_measure_le_lem_66 (IsMvpolyPolyIdealEqZeroPred12 W V) (u C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A)
      (u₀ C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V), CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd h_supp_subset_hyp_32
    linarith
  have h0 : tensorLiouvilleDef_126 (ρ • IsMvpolyPolyIdealEqZeroPred12 W C) (IsMvpolyPolyIdealEqZeroPred12 W V) = 0 :=
    convex_measure_eq_zero_lem_192 h_step_hyp_40454 (ConvexMeasureConeNs14.smul (convex_measure_eq_lem_3042 hC.1) ρ) h_step_hyp_51402 h_step_hyp_47076
  have h3 : tensorLiouvilleDef_126 (u₀ C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A) (IsMvpolyPolyIdealEqZeroPred12 W V) ≤
      tensorLiouvilleDef_126 ((u₀ C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) (IsMvpolyPolyIdealEqZeroPred12 W V) := by
    have hb := CoreArithmeticNs3666.convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 W V) (u₀ C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A) (ρ • IsMvpolyPolyIdealEqZeroPred12 W C)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V) (u₀ C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A), CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V) (ρ • IsMvpolyPolyIdealEqZeroPred12 W C),
      CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V)] at hb
    linarith
  have e1 : (u₀ C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C =
      u₀ C ⊞₂ (ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 (u₀ C) (ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A), ← (convex_measure_eq_lem_3186 h_step_hyp_3600 h_step_hyp_52192 h_step_hyp_7264 hfC h_step_hyp_51402).2]
    exact ConvexMeasureNs506.convex_measure_eq_lem_6716 h_step_hyp_3600 h_step_hyp_52192 h_step_hyp_7264 hfC h_step_hyp_51402
  have e2 : ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) A ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C = ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) E ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C := by
    have h := convex_measure_eq_lem_5502 S hB (fun _ μ _ => hρ 0 μ) A C hAC
    rw [h_eq_hyp_3770] at h
    exact h.symm
  have matrix_linear_eq_lem_9940 : u₀ C ⊞₂ (ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) E ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) =
      ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) E ⊞₂ (u₀ C ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) :=
    (ConvexMeasureNs506.convex_measure_eq_lem_6716 h_step_hyp_29998 h_step_hyp_51814 h_step_hyp_47162 hfC h_step_hyp_51402).symm
  have h_le_hyp_9538 : IsMvpolyPolyIdealEqZeroPred12 W C = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J) :=
    (WittSubspaceNs122.Is.top h_abs_le_hyp_124).symm.trans
      (WittSubspaceNs122.Is.top ((CombinatoricsGraphNs104.convex_measure_iff_lem_158).2 (convex_measure_iff_lem_304 J)))
  have hX : ConvexMeasureConeNs14 (u₀ C ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) := by
    have hk := ConvexMeasureConeNs26.polynomial_rings_prop_lem_2038 (W := W) (hfC.convex_measure_prop_lem_1182 h_step_hyp_53434)
    have h_step_hyp_12440 : IsConvexMeasureExistsPred128 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J)) :=
      ⟨J, (convex_measure_eq_lem_6708 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 J)).convex_measure_prop_lem_1182 (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 J)⟩
    have h := (convex_measure_prop_lem_938 (disjoint_eq_lem_36 J) ⟨convex_measure_eq_lem_3042 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 J), h_step_hyp_12440⟩
      ⟨CoreArithmeticConeNs.matrix_linear_eq_lem_8038 J, ⟨J, CoreArithmeticConeNs.matrix_linear_eq_lem_10510 J⟩⟩ h_ne_zero_hyp_828 hk ρ).1
    rw [h_le_hyp_9538]
    exact h
  have h_step_hyp_45428 : ConvexMeasureConeNs2 C (u₀ C ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) := ConvexMeasureNs506.convex_measure_eq_lem_178 hfC h_step_hyp_51402
  have h5 : tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) E ⊞₂ (u₀ C ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C)) (IsMvpolyPolyIdealEqZeroPred12 W V) =
      tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) E) (IsMvpolyPolyIdealEqZeroPred12 W V) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090]
    exact ConvexMeasureNs878.convex_measure_eq_lem_3396 h_step_hyp_32004 hX h_step_hyp_45428 (h_step_hyp_47162.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 E V))
      (h_step_hyp_47076.mono (CombinatoricsGraphNs104.inj_eq_lem_156 E V))
  rw [e1, e2, matrix_linear_eq_lem_9940, h5] at h3
  have mvpoly_poly_tot_deg_le_lem_206 : 0 ≤ δ₀ * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V) := mul_nonneg hδ₀ h_supp_subset_hyp_32
  have hsplit : (δ + 3 * δ₀) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V) = δ * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V) + δ₀ * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V) + 2 * (δ₀ * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V)) := by
    ring
  rw [hsplit]
  linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398
