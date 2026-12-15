module
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.ConvexMeasure.ConeSubmoduleLe94
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.ConeConvexMeasureMemPart2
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

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1588

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

theorem convex_measure_prop_of_zmod_lem_102 {u : (towerBound → Fin (r + 1) → ZMod (p ^ n)) → W.M.F}
    (hN : ∀ E, MatrixLinearNs1134 E → ConvexMeasureConeNs14 (u E)) (hfix : ∀ E, MatrixLinearNs1134 E → ConvexMeasureConeNs2 E (u E)) {η : ℕ → ℝ → ℝ≥0}
    (hη : ConvexMeasureNs1910 n η) {ρ : ℝ≥0} (h_step_hyp_2368 : ∀ m μ, η m μ ≤ ρ)
    (hshift : ∀ E D' : towerBound → Fin (r + 1) → ZMod (p ^ n), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E D') →
      u E ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) D' = u (fun o => E o - D' o) ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) D')
    {E : towerBound → Fin (r + 1) → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) {Γ : Type} {V : towerBound → Γ} (hV : Loc V)
    {Y : W.M.F} (hY : ConvexMeasureConeNs2 V Y) :
    tensorLiouvilleDef_126 (u E) Y ≤ tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) E) Y := by
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_le_hyp_11556 : DependsOn (mvpoly_poly_eq_lem_28 E V) ((I₁ ∪ I₂ : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    CombinatoricsGraphNs104.convex_measure_prop_lem_56 hI₁ hI₂
  obtain ⟨C, J, h_le_hyp_3272, hC, h_abs_le_hyp_124⟩ := disjoint_exists_lem_62 (Fin (r + 1) → ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_step_hyp_53434 : DependsOn C (J : Set CombinatoricsGraphNs16) := CombinatoricsGraphNs104.card_eq_lem_652 h_abs_le_hyp_124
  have h_step_hyp_32004 : Indep C (mvpoly_poly_eq_lem_28 E V) := convex_measure_prop_of_disjoint_lem_2 h_step_hyp_53434 h_le_hyp_11556 h_le_hyp_3272.symm
  have hCE : Indep C E :=
    h_step_hyp_32004.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 C) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 E V)
  have h_step_hyp_40454 : Indep C V :=
    h_step_hyp_32004.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 C) (CombinatoricsGraphNs104.inj_eq_lem_156 E V)
  have h_step_hyp_20452 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C E) := convex_measure_iff_lem_102.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, h_step_hyp_60346⟩ : ∃ A : towerBound → Fin (r + 1) → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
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
  have h_eq_hyp_3770 : (fun ω => A ω + C ω) = E := by
    funext ω
    rw [h_step_hyp_60346]
    exact sub_add_cancel (E ω) (C ω)
  have h_step_hyp_34948 := convex_measure_eq_lem_2708 S (fun _ : Fin (r + 1) => hη)
  have h_step_hyp_37646 : ConvexMeasureConeNs14 (ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) A) := h_step_hyp_34948.coreArithmeticDef_824 A hA
  have h_step_hyp_4228 : ConvexMeasureConeNs2 A (ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) A) := h_step_hyp_34948.eqv.polynomial_rings_exists_lem hA
  have h_step_hyp_160 : ConvexMeasureConeNs14 (ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) E) := h_step_hyp_34948.coreArithmeticDef_824 E hE
  have h_step_hyp_51344 : ConvexMeasureConeNs2 E (ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) E) := h_step_hyp_34948.eqv.polynomial_rings_exists_lem hE
  have h_ne_zero_hyp_828 : ConvexMeasureConeNs14 (u C) := hN C hC
  have hfC : ConvexMeasureConeNs2 C (u C) := hfix C hC
  have h_step_hyp_51402 : ConvexMeasureConeNs2 C (ρ • IsMvpolyPolyIdealEqZeroPred12 W C) := ConvexMeasureNs506.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hC.1) ρ
  have h_step_hyp_15150 : ∀ α, MatrixLinearNs1134 fun ω => A ω α :=
    fun α => ((convex_measure_iff_lem_316 (E := fun α ω => A ω α)).1 hA).1 α
  have hpos : 0 ≤ tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) A) Y := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
    refine le_trans ?_ (abs_sum_le_lem_160 _ Finset.univ _)
    refine Finset.sum_nonneg fun α _ => ?_
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
    exact core_arithmetic_lt_lem_72 S hη (h_step_hyp_15150 α) (hY.convex_measure_eq_lem_7594 ⟨I₂, hI₂⟩)
  have h1 : tensorLiouvilleDef_126 (u E) Y ≤ tensorLiouvilleDef_126 (u E ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) A) Y := by
    have hb := CoreArithmeticNs3666.convex_measure_le_lem_3684 Y (u E) (ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) A)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 Y (u E), CoreArithmeticNs3666.convex_measure_eq_lem_500 Y (ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) A), CoreArithmeticNs3666.convex_measure_eq_lem_500 Y] at hb
    linarith
  have h2 : u E ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) A = u C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) A := by
    have hd := hshift E A h_step_hyp_8266
    rw [h_eq_hyp_3554] at hd
    exact hd
  have h3 : tensorLiouvilleDef_126 (u C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) A) Y ≤
      tensorLiouvilleDef_126 ((u C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) A) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) Y := by
    have hb := CoreArithmeticNs3666.convex_measure_le_lem_3684 Y (u C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) A) (ρ • IsMvpolyPolyIdealEqZeroPred12 W C)
    have h0 : tensorLiouvilleDef_126 (ρ • IsMvpolyPolyIdealEqZeroPred12 W C) Y = 0 := convex_measure_eq_zero_lem_192 h_step_hyp_40454 (ConvexMeasureConeNs14.smul (convex_measure_eq_lem_3042 hC.1) ρ) h_step_hyp_51402 hY
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 Y (u C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) A), CoreArithmeticNs3666.convex_measure_eq_lem_500 Y (ρ • IsMvpolyPolyIdealEqZeroPred12 W C),
      CoreArithmeticNs3666.convex_measure_eq_lem_500 Y] at hb
    linarith
  have e1 : (u C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) A) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C =
      u C ⊞₂ (ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) A ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 (u C) (ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) A), ← (convex_measure_eq_lem_3186 h_step_hyp_3600 h_step_hyp_37646 h_step_hyp_4228 hfC h_step_hyp_51402).2]
    exact ConvexMeasureNs506.convex_measure_eq_lem_6716 h_step_hyp_3600 h_step_hyp_37646 h_step_hyp_4228 hfC h_step_hyp_51402
  have e2 : ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) A ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C = ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) E ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C := by
    have h := convex_measure_eq_lem_5502 S (fun _ : Fin (r + 1) => hη) (fun _ μ _ => h_step_hyp_2368 0 μ) A C hAC
    rw [h_eq_hyp_3770] at h
    exact h.symm
  have matrix_linear_eq_lem_9940 : u C ⊞₂ (ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) E ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) =
      ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) E ⊞₂ (u C ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) :=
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
  have h5 : tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) E ⊞₂ (u C ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C)) Y = tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) E) Y := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090]
    exact ConvexMeasureNs878.convex_measure_eq_lem_3396 h_step_hyp_32004 hX h_step_hyp_45428 (h_step_hyp_51344.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 E V))
      (hY.mono (CombinatoricsGraphNs104.inj_eq_lem_156 E V))
  rw [e1, e2, matrix_linear_eq_lem_9940, h5] at h3
  rw [h2] at h1
  linarith

def zmodZmodDef_234 (s : ZMod (p ^ n)) : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) where
  toFun := sumDef_528 s
  invFun := sumDef_528 (-s)
  left_inv x := by
    simp only [sumDef_528, Matrix.mulVec_mulVec, matrix_eq_lem_2174, neg_add_cancel, matrix_ne_lem_16, Matrix.one_mulVec]
  right_inv x := by
    simp only [sumDef_528, Matrix.mulVec_mulVec, matrix_eq_lem_2174, add_neg_cancel, matrix_ne_lem_16, Matrix.one_mulVec]

theorem convex_measure_eq_of_zmod_lem_616 (e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)))
    {E E' : towerBound → Fin (r + 1) → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => e (E ω)) fun ω => e (E' ω)) := by
  have h1 := MatrixLinearNs1134.wittSubspaceDef_454 h (fun _ => e)
  have h2 := MatrixLinearNs1134.wittSubspaceDef_454 h1.swap (fun _ => e)
  exact h2.swap

theorem convex_measure_eq_of_zmod_lem_224 {t : AbsAbsStruct r} (ht : IsConvexMeasureEqPred56 n t) {η : ℕ → ℝ → ℝ≥0} (hη : ConvexMeasureNs1910 n η)
    (hle : ∀ i m μ, t i m μ ≤ η m μ) (v : Node2) (E D' : towerBound → Fin (r + 1) → ZMod (p ^ n))
    (h_le_hyp_2940 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E D')) :
    IsAbsZmodPropPred8 S n t E v ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) D' =
      IsAbsZmodPropPred8 S n t (fun o => E o - D' o) v ⊞₂ ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) D' := by
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => E o - D' o) D') := by
    have h' := MatrixLinearNs1134.matrix_linear_eq_lem_2346 h_le_hyp_2940 (fun d => -d)
    simpa only [sub_eq_add_neg] using h'
  have hD : MatrixLinearNs1134 D' := h_step_hyp_18170.swap.computable_eq_lem_10
  cases v with
  | none =>
    have hL := core_arithmetic_le_lem_760 S (A := t ∘ Fin.rev) (B := fun _ => η) (fun i => ht _) (fun _ => hη)
      (fun α i μ _ => hle _ i μ) _ _ h_step_hyp_18170
    simp only [sub_add_cancel] at hL
    simp only [IsAbsZmodPropPred8, zmodDef_228]
    exact hL
  | some v =>
    have h_step_hyp_44966 : IsConvexMeasureEqPred56 n (fun _ : Fin (r + 1) => η) := fun _ => hη
    have hc := convex_measure_eq_lem_7518 S h_step_hyp_44966 (fun _ => rfl) hD (some v)
    have hp := convex_measure_eq_of_zmod_lem_616 (zmodZmodDef_234 (r := r) (v : ZMod (p ^ n))) h_step_hyp_18170
    have hL := core_arithmetic_le_lem_760 S (A := t) (B := fun _ => η) ht (fun _ => hη) (fun α i μ _ => hle α i μ) _ _ hp
    simp only [zmodZmodDef_234, Equiv.coe_fn_mk, sumDef_528, ← Matrix.mulVec_add, sub_add_cancel] at hL
    simp only [IsAbsZmodPropPred8, zmodZmodDef_46, sumDef_528] at hc ⊢
    rw [← hc]
    exact hL

theorem convex_measure_le_lem_3516 (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {t : AbsAbsStruct r} (ht : IsConvexMeasureEqPred56 n t) {η : ℕ → ℝ → ℝ≥0}
    (hη : AnalyticZeroFree.ConvexMeasureNs1910 n η) (hle : ∀ i m μ, t i m μ ≤ η m μ) (u : Node2) {Γ : Type} {V : towerBound → Γ}
    (hV : Loc V) {Y : W.M.F} (hY : ConvexMeasureConeNs2 V Y) :
    tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n t Z u) Y ≤ tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun _ => η) Z) Y := by
  obtain ⟨ρ, hρ⟩ := hη.2.1
  exact convex_measure_prop_of_zmod_lem_102 S (u := fun E => IsAbsZmodPropPred8 S n t E u) (fun E hE => abs_eq_lem_548 S ht hE u)
    (fun E hE => abs_eq_lem_228 S ht hE u) hη hρ (convex_measure_eq_of_zmod_lem_224 S ht hη hle u) IsConvexMeasureExistsPred82 hV hY

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1588
