module

public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.CoreArithmetic.ArtinGaloisNs38Matrix646
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
public import Proofs.CoreArithmetic.CoreArithmeticConeNsConeCoreArithmeticEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90
public import Proofs.ConvexMeasure.AnalyticZeroFreeMono
public import Proofs.ConvexMeasure.AnalyticZeroFreeFieldConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1578ConvexMeasureCard
public import Proofs.ConvexMeasure.ConvexMeasureNs1578ZmodNeCard
public import Proofs.ConvexMeasure.ConvexMeasureNs1578ConvexMeasureLe

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

section CharP

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

omit [W.IsDense] in
private theorem convex_measure_eq_of_zmod_lem_108 {F : towerBound → σ → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) (α : σ) : MatrixLinearNs1134 fun ω => F ω α :=
  ((convex_measure_iff_lem_316 (E := fun α ω => F ω α)).1 hF).1 α

private theorem convex_measure_le_of_zmod_lem_52 {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ConvexMeasureNs1910 n (A α))
    (hB : ∀ α, ConvexMeasureNs1910 n (B α)) (hle : ∀ α m μ, A α m μ ≤ B α m μ) {F : towerBound → σ → ZMod (p ^ n)}
    (hF : MatrixLinearNs1134 F) {Γ : Type} {V : towerBound → Γ} (hV : Loc V) :
    tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n A F) (IsMvpolyPolyIdealEqZeroPred12 W V) ≤ tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n B F) (IsMvpolyPolyIdealEqZeroPred12 W V) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, ∀ α m μ, B α m μ ≤ ρ := by
    choose b hb using fun α => (hB α).2.1
    exact ⟨∑ α, b α, fun α m μ =>
      (hb α m μ).trans (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ α))⟩
  obtain ⟨I₁, hI₁⟩ := hF.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_step_hyp_50128 : DependsOn (mvpoly_poly_eq_lem_28 F V) ((I₁ ∪ I₂ : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    CombinatoricsGraphNs104.convex_measure_prop_lem_56 hI₁ hI₂
  obtain ⟨C, J, h_le_hyp_3272, hC, h_abs_le_hyp_124⟩ := disjoint_exists_lem_62 (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_step_hyp_53434 : DependsOn C (J : Set CombinatoricsGraphNs16) := CombinatoricsGraphNs104.card_eq_lem_652 h_abs_le_hyp_124
  have h_step_hyp_51004 : Indep C (mvpoly_poly_eq_lem_28 F V) := convex_measure_prop_of_disjoint_lem_2 h_step_hyp_53434 h_step_hyp_50128 h_le_hyp_3272.symm
  have hCF : Indep C F :=
    h_step_hyp_51004.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 C) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 F V)
  have h_step_hyp_40454 : Indep C V :=
    h_step_hyp_51004.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 C) (CombinatoricsGraphNs104.inj_eq_lem_156 F V)
  have h_step_hyp_14010 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C F) := convex_measure_iff_lem_102.2 ⟨hC, hF, hCF⟩
  obtain ⟨G, h_step_hyp_17858⟩ : ∃ G : towerBound → σ → ZMod (p ^ n), G = fun ω => F ω - C ω := ⟨_, rfl⟩
  have val_fld_656 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 G C) := by
    have h := MatrixLinearNs1134.matrix_linear_eq_lem_2346 h_step_hyp_14010.swap (fun c => -c)
    rw [h_step_hyp_17858]
    simpa only [sub_eq_add_neg] using h
  have h_step_hyp_55322 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C G) := val_fld_656.swap
  have hG : MatrixLinearNs1134 G := val_fld_656.computable_eq_lem_10
  have h_step_hyp_22286 : Indep G C := val_fld_656.mvpoly_poly_val_le_lem
  have h_step_hyp_39524 : Indep F C := hCF.symm
  have h_eq_hyp_7374 : (fun ω => G ω + C ω) = F := by
    funext ω
    rw [h_step_hyp_17858]
    exact sub_add_cancel (F ω) (C ω)
  have h_eq_hyp_8732 : (fun ω => C ω + G ω) = F := by
    funext ω
    rw [h_step_hyp_17858]
    exact add_sub_cancel (C ω) (F ω)
  have h_mem_hyp_2742 := convex_measure_eq_lem_2708 S hA
  have hNB := convex_measure_eq_lem_2708 S hB
  have h_step_hyp_35420 : ConvexMeasureConeNs14 (ideal_mem_of_mvpoly_poly_lem S n B G) := hNB.coreArithmeticDef_824 G hG
  have h_step_hyp_62464 : ConvexMeasureConeNs2 G (ideal_mem_of_mvpoly_poly_lem S n B G) := convex_measure_eq_lem_2588 S hB hG
  have h_step_hyp_20270 : ConvexMeasureConeNs14 (ideal_mem_of_mvpoly_poly_lem S n B F) := hNB.coreArithmeticDef_824 F hF
  have h_step_hyp_47144 : ConvexMeasureConeNs2 F (ideal_mem_of_mvpoly_poly_lem S n B F) := convex_measure_eq_lem_2588 S hB hF
  have h_step_hyp_47076 : ConvexMeasureConeNs2 V (IsMvpolyPolyIdealEqZeroPred12 W V) := convex_measure_eq_lem_6708 ⟨I₂, hI₂⟩
  have h_ne_zero_hyp_828 : ConvexMeasureConeNs14 (ideal_mem_of_mvpoly_poly_lem S n A C) := h_mem_hyp_2742.coreArithmeticDef_824 C hC
  have hfC : ConvexMeasureConeNs2 C (ideal_mem_of_mvpoly_poly_lem S n A C) := convex_measure_eq_lem_2588 S hA hC
  have h_step_hyp_51402 : ConvexMeasureConeNs2 C (ρ • IsMvpolyPolyIdealEqZeroPred12 W C) := ConvexMeasureNs506.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hC.1) ρ
  have hpos : 0 ≤ tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n B G) (IsMvpolyPolyIdealEqZeroPred12 W V) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
    show 0 ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W V) (core_arithmetic_prop_lem_1546 Finset.univ fun α => primeZmodDef_20 S n (B α) fun ω => G ω α)
    refine le_trans (Finset.sum_nonneg fun α _ => ?_) (abs_sum_le_lem_160 (IsMvpolyPolyIdealEqZeroPred12 W V) Finset.univ _)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
    exact core_arithmetic_lt_lem_72 S (hB α) (convex_measure_eq_of_zmod_lem_108 hG α) (h_step_hyp_47076.convex_measure_eq_lem_7594 ⟨I₂, hI₂⟩)
  have h1 : tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n A F) (IsMvpolyPolyIdealEqZeroPred12 W V) ≤ tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n A F ⊞₂ ideal_mem_of_mvpoly_poly_lem S n B G) (IsMvpolyPolyIdealEqZeroPred12 W V) := by
    have hb := CoreArithmeticNs3666.convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 W V) (ideal_mem_of_mvpoly_poly_lem S n A F) (ideal_mem_of_mvpoly_poly_lem S n B G)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V) (ideal_mem_of_mvpoly_poly_lem S n A F), CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V) (ideal_mem_of_mvpoly_poly_lem S n B G),
      CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V)] at hb
    linarith
  have h2 : ideal_mem_of_mvpoly_poly_lem S n A F ⊞₂ ideal_mem_of_mvpoly_poly_lem S n B G = ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n B G := by
    have h := core_arithmetic_le_lem_760 S hA hB (fun α i μ _ => hle α i μ) C G h_step_hyp_55322
    rw [h_eq_hyp_8732] at h
    exact h
  have h0 : tensorLiouvilleDef_126 (ρ • IsMvpolyPolyIdealEqZeroPred12 W C) (IsMvpolyPolyIdealEqZeroPred12 W V) = 0 :=
    convex_measure_eq_zero_lem_192 h_step_hyp_40454 (ConvexMeasureConeNs14.smul (convex_measure_eq_lem_3042 hC.1) ρ) h_step_hyp_51402 h_step_hyp_47076
  have h3 : tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n B G) (IsMvpolyPolyIdealEqZeroPred12 W V) ≤
      tensorLiouvilleDef_126 ((ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n B G) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) (IsMvpolyPolyIdealEqZeroPred12 W V) := by
    have hb := CoreArithmeticNs3666.convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 W V) (ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n B G) (ρ • IsMvpolyPolyIdealEqZeroPred12 W C)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V) (ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n B G), CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V) (ρ • IsMvpolyPolyIdealEqZeroPred12 W C),
      CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V)] at hb
    linarith
  have e1 : (ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ideal_mem_of_mvpoly_poly_lem S n B G) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C =
      ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ (ideal_mem_of_mvpoly_poly_lem S n B G ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 (ideal_mem_of_mvpoly_poly_lem S n A C) (ideal_mem_of_mvpoly_poly_lem S n B G), ← (convex_measure_eq_lem_3186 h_step_hyp_22286 h_step_hyp_35420 h_step_hyp_62464 hfC h_step_hyp_51402).2]
    exact ConvexMeasureNs506.convex_measure_eq_lem_6716 h_step_hyp_22286 h_step_hyp_35420 h_step_hyp_62464 hfC h_step_hyp_51402
  have e2 : ideal_mem_of_mvpoly_poly_lem S n B G ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C = ideal_mem_of_mvpoly_poly_lem S n B F ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C := by
    have h := convex_measure_eq_lem_5502 S hB (fun α μ _ => hρ α 0 μ) G C val_fld_656
    rw [h_eq_hyp_7374] at h
    exact h.symm
  have matrix_linear_eq_lem_9940 : ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ (ideal_mem_of_mvpoly_poly_lem S n B F ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) =
      ideal_mem_of_mvpoly_poly_lem S n B F ⊞₂ (ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) :=
    (ConvexMeasureNs506.convex_measure_eq_lem_6716 h_step_hyp_39524 h_step_hyp_20270 h_step_hyp_47144 hfC h_step_hyp_51402).symm
  have h_le_hyp_9538 : IsMvpolyPolyIdealEqZeroPred12 W C = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J) :=
    (WittSubspaceNs122.Is.top h_abs_le_hyp_124).symm.trans
      (WittSubspaceNs122.Is.top ((CombinatoricsGraphNs104.convex_measure_iff_lem_158).2 (convex_measure_iff_lem_304 J)))
  have hX : ConvexMeasureConeNs14 (ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) := by
    have hk := ConvexMeasureConeNs26.polynomial_rings_prop_lem_2038 (W := W) (hfC.convex_measure_prop_lem_1182 h_step_hyp_53434)
    have h_step_hyp_12440 : IsConvexMeasureExistsPred128 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J)) :=
      ⟨J, (convex_measure_eq_lem_6708 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 J)).convex_measure_prop_lem_1182 (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 J)⟩
    have h := (convex_measure_prop_lem_938 (disjoint_eq_lem_36 J) ⟨convex_measure_eq_lem_3042 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 J), h_step_hyp_12440⟩
      ⟨CoreArithmeticConeNs.matrix_linear_eq_lem_8038 J, ⟨J, CoreArithmeticConeNs.matrix_linear_eq_lem_10510 J⟩⟩ h_ne_zero_hyp_828 hk ρ).1
    rw [h_le_hyp_9538]
    exact h
  have h_step_hyp_45428 : ConvexMeasureConeNs2 C (ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C) := ConvexMeasureNs506.convex_measure_eq_lem_178 hfC h_step_hyp_51402
  have h5 : tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n B F ⊞₂ (ideal_mem_of_mvpoly_poly_lem S n A C ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W C)) (IsMvpolyPolyIdealEqZeroPred12 W V) = tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n B F) (IsMvpolyPolyIdealEqZeroPred12 W V) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090]
    exact ConvexMeasureNs878.convex_measure_eq_lem_3396 h_step_hyp_51004 hX h_step_hyp_45428 (h_step_hyp_47144.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 F V))
      (h_step_hyp_47076.mono (CombinatoricsGraphNs104.inj_eq_lem_156 F V))
  rw [e1, e2, matrix_linear_eq_lem_9940, h5] at h3
  rw [h2] at h1
  linarith

theorem zmod_le_of_matrix_det_lem {a : σ → ℕ → ℝ → ℝ≥0} {s : ℕ → ℝ → ℝ≥0} (ha : ∀ α, ConvexMeasureNs1910 n (a α))
    (hs : ConvexMeasureNs1910 n s) (hle : ∀ α m μ, a α m μ ≤ s m μ) (g : Matrix σ σ ℤ)
    (hg : IsUnit ((g.det : ℤ) : ZMod p)) {E : towerBound → σ → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) {Γ : Type}
    {V : towerBound → Γ} (hV : Loc V) :
    tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n a fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (IsMvpolyPolyIdealEqZeroPred12 W V) ≤
      tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) E) (IsMvpolyPolyIdealEqZeroPred12 W V) := by
  have diff_det_eq_of_matrix_lem_6 : (g.map (Int.cast : ℤ → ZMod (p ^ n))).det = ((g.det : ℤ) : ZMod (p ^ n)) :=
    (RingHom.map_det (Int.castRingHom (ZMod (p ^ n))) g).symm
  have h_det_eq_hyp_18 : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))).det := by
    rw [diff_det_eq_of_matrix_lem_6, ZMod.coe_int_isUnit_iff_isCoprime]
    rw [ZMod.coe_int_isUnit_iff_isCoprime] at hg
    push_cast
    first | exact hg.pow_left | exact hg.pow_right
  have h_det_hyp_42 : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))) := (Matrix.isUnit_iff_isUnit_det _).2 h_det_eq_hyp_18
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun v => g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v
      invFun := fun v => (g.map (Int.cast : ℤ → ZMod (p ^ n)))⁻¹ *ᵥ v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h_det_eq_hyp_18]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h_det_eq_hyp_18] }
  have h_le_hyp_1368 : MatrixLinearNs1134 fun ω => e (E ω) := hE.comp (convex_measure_eq_lem_4216 e)
  have h_step_hyp_37920 : ∀ v : σ → ZMod (p ^ n),
      ArtinDedekindLSeries.ArtinGaloisNs38.matrixDef_646 (fun x : Unit × σ => x.2) (h_det_hyp_42.unit : Matrix σ σ (ZMod (p ^ n))) v =
        g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v := by
    intro v
    funext t
    simp only [ArtinDedekindLSeries.ArtinGaloisNs38.matrixDef_646]
    split_ifs with h
    · have hc : h.choose.2 = t := h.choose_spec
      simp only [hc, IsUnit.unit_spec, Matrix.mulVec, dotProduct]
    · exact absurd ⟨((), t), rfl⟩ h
  have hgl := ArtinDedekindLSeries.ArtinGaloisNs38.matrix_zmod_eq_of_inj_lem_2 S (κ := Unit) (e := fun x : Unit × σ => x.2)
    (fun x y h => Prod.ext (Subsingleton.elim _ _) h) (A := fun _ => s) (fun _ => hs)
    (fun _ _ _ => rfl) h_det_hyp_42.unit hE
  simp only [h_step_hyp_37920] at hgl
  calc tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n a fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (IsMvpolyPolyIdealEqZeroPred12 W V)
      ≤ tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (IsMvpolyPolyIdealEqZeroPred12 W V) :=
        convex_measure_le_of_zmod_lem_52 S ha (fun _ => hs) hle h_le_hyp_1368 hV
    _ = tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n (fun _ => s) E) (IsMvpolyPolyIdealEqZeroPred12 W V) := by rw [hgl]

end CharP

section Frame

private theorem zmod_eq_of_matrix_det_lem_8 {p : ℕ} [Fact p.Prime] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (g : Matrix σ σ ℤ) (hg : IsUnit ((g.det : ℤ) : ZMod p)) {E : towerBound → σ → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    MatrixLinearNs1134 fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω := by
  have diff_det_eq_of_matrix_lem_6 : (g.map (Int.cast : ℤ → ZMod (p ^ n))).det = ((g.det : ℤ) : ZMod (p ^ n)) :=
    (RingHom.map_det (Int.castRingHom (ZMod (p ^ n))) g).symm
  have h_det_eq_hyp_18 : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))).det := by
    rw [diff_det_eq_of_matrix_lem_6, ZMod.coe_int_isUnit_iff_isCoprime]
    rw [ZMod.coe_int_isUnit_iff_isCoprime] at hg
    push_cast
    first | exact hg.pow_left | exact hg.pow_right
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun v => g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v
      invFun := fun v => (g.map (Int.cast : ℤ → ZMod (p ^ n)))⁻¹ *ᵥ v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h_det_eq_hyp_18]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h_det_eq_hyp_18] }
  exact hE.comp (convex_measure_eq_lem_4216 e)

end Frame

section Rat

variable (w : AnalyticZeroFree.CombinatoricsGraphNs232) {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_prop_of_matrix_det_lem_8 {sc : CoreArithmeticNs3364} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {s : ℕ → ℝ → ℝ≥0} (hle : ∀ α m μ, a α m μ ≤ s m μ)
    (J : ∀ α, w.ConvexMeasureNs1206 sc (q' α) (a α)) (J' : ∀ α, w.ConvexMeasureNs1206 sc (q α) s) (g : Matrix σ σ ℤ)
    (h_step_hyp_13988 : ∀ P ∈ sc.ω.S, IsUnit ((g.det : ℤ) : ZMod (P : ℕ))) {X : ∀ α, towerBound → ZMod (q α)}
    {X' : ∀ α, towerBound → ZMod (q' α)} (hX : MatrixLinearNs1134 fun ω α => X α ω) (hX' : MatrixLinearNs1134 fun ω α => X' α ω)
    (h_step_hyp_30444 : ∀ α, card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (X' α) ω ≠ ∑ β, g α β * core_arithmetic_iff_lem_206 (X β) ω) ≤ sc.τ / 4)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) {Γ : Type} {V : towerBound → Γ}
    (hV : Loc V) (val_fld_5230 : H V ≤ sc.T) :
    tensorLiouvilleDef_126 (w.IsZmodEqPred2 J X') (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ≤
      tensorLiouvilleDef_126 (w.IsZmodEqPred2 J' X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) + 1000 * sc.e * sc.T * Fintype.card σ := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have h1 : w.IsZmodEqPred2 J X' = 0 := by
      unfold CombinatoricsGraphNs232.IsZmodEqPred2 core_arithmetic_prop_lem_1546
      simp [Finset.univ_eq_empty]
    have h2 : w.IsZmodEqPred2 J' X = 0 := by
      unfold CombinatoricsGraphNs232.IsZmodEqPred2 core_arithmetic_prop_lem_1546
      simp [Finset.univ_eq_empty]
    rw [h1, h2]
    simp
  obtain ⟨α₀⟩ := hσ
  have hs : ConvexMeasureNs1910 sc.n s := (J' α₀).convex_measure_eq_lem_2594
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have hτ : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have h_step_hyp_3462 : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have h_le_hyp_3612 : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have h_sum_hyp_338 : 1 ≤ √sc.T := by nlinarith only [h_step_hyp_3462, h_le_hyp_3612, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [h_sum_hyp_338, h_le_hyp_3612, h_step_hyp_3462]
  have h_step_hyp_45112 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ^ 2 = H V := convex_measure_eq_lem_5852 hV
  have matrix_linear_prop_lem_2316 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) := convex_measure_eq_zero_lem_728 _
  have submodule_le_lem_172 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ≤ √sc.T := by nlinarith only [h_step_hyp_45112, val_fld_5230, h_step_hyp_3462, matrix_linear_prop_lem_2316, h_le_hyp_3612]
  have val_fld_4070 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  obtain ⟨δ, h_step_hyp_17576⟩ : ∃ d : ℝ, d = 66 * (Fintype.card σ : ℝ) * sc.e * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) :=
    ⟨_, rfl⟩
  have hδ : 0 ≤ δ := by rw [h_step_hyp_17576]; positivity
  have hA := ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1578.zmod_ne_of_card_lem w J hX' hN
  have hB := ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1578.zmod_ne_of_card_lem w J' hX hN
  have hP : sc.ω.ConvexMeasureNs2124 (1 / 4) fun P =>
      ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (fun ω α => E α ω) →
        (∀ α, card_abs_prod_le_lem (fun ω => E α ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (X α)) ω) ≤ sc.τ) →
        tensorLiouvilleDef_126 (w.A.primeDef_126 P (w.IsZmodEqPred2 J X')) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) ≤
          1 * tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n s (E α)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) + δ := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω hA hB) (by norm_num) ?_
    rintro P h_step_hyp_36616 ⟨h_step_hyp_15192, h_le_hyp_15198⟩ E h_step_hyp_57612 h_le_hyp_11748
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P h_step_hyp_36616
    obtain ⟨Ê, h_step_hyp_56398, h_step_hyp_458, h_step_hyp_3676⟩ := ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1578.zmod_eq_of_matrix_prime_lem_4 g h_step_hyp_36616 hX h_step_hyp_30444 hq
    obtain ⟨G, hG⟩ : ∃ G : σ → towerBound → ZMod ((P : ℕ) ^ sc.n),
        G = fun α ω => (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => Ê β ω) α := ⟨_, rfl⟩
    have h_det_hyp_70 : MatrixLinearNs1134 fun ω α => G α ω := by
      rw [hG]
      exact zmod_eq_of_matrix_det_lem_8 g (h_step_hyp_13988 P h_step_hyp_36616) h_step_hyp_56398
    have h_step_hyp_26470 : ∀ α, card_abs_prod_le_lem (fun ω => G α ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (X' α)) ω) ≤ sc.τ := by
      rw [hG]
      exact h_step_hyp_3676
    have h_step_hyp_11910 : ∀ α, card_abs_prod_le_lem (fun ω => Ê α ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (X α)) ω) ≤ sc.τ := fun α =>
      (h_step_hyp_458 α).trans (by linarith)
    have d1 := h_step_hyp_15192 G h_det_hyp_70 h_step_hyp_26470
    have d2 := h_le_hyp_15198 Ê h_step_hyp_56398 h_step_hyp_11910
    have d3 := h_le_hyp_15198 E h_step_hyp_57612 h_le_hyp_11748
    have hrf : w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) = IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V := convex_measure_eq_lem_3152 P hV
    have h_step_hyp_49560 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) = norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) := by
      rw [← hrf, MatrixLinearNs110.convex_measure_eq_lem_3584]
    have h_step_hyp_61688 : (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (a α) (G α)) =
        (w.core P).convexMeasureDef_4 (ideal_mem_of_mvpoly_poly_lem (w.sys P h7) sc.n a fun ω =>
          g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => Ê β ω) := by
      rw [hG]
      simp only [CombinatoricsGraphNs232.cone_2, dif_pos h7, ideal_mem_of_mvpoly_poly_lem, AnalyticZeroFree.convex_measure_eq_lem_4208]
    have h_mem_hyp_1054 : (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n s (Ê α)) =
        (w.core P).convexMeasureDef_4 (ideal_mem_of_mvpoly_poly_lem (w.sys P h7) sc.n (fun _ => s) fun ω β => Ê β ω) := by
      simp only [CombinatoricsGraphNs232.cone_2, dif_pos h7, ideal_mem_of_mvpoly_poly_lem, AnalyticZeroFree.convex_measure_eq_lem_4208]
    have hmono := zmod_le_of_matrix_det_lem (w.sys P h7) (fun α => (J α).convex_measure_eq_lem_2594) hs hle g (h_step_hyp_13988 P h_step_hyp_36616) h_step_hyp_56398 hV
    have h_finrank_submodule_eq_hyp_2 : tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (a α) (G α)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) ≤
        tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n s (Ê α)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) := by
      rw [h_step_hyp_61688, h_mem_hyp_1054, ← (w.core P).convex_measure_iff_lem_276 hV, ((w.core P).convex_measure_eq_lem_6734 _ _).1, ((w.core P).convex_measure_eq_lem_6734 _ _).1]
      exact hmono
    have L : ∀ x y : (w.A.res P).M.F, tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) ≤
        tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) + norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) * dist x y := fun x y => by
      have h1 := convex_measure_le_lem_66 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) x y
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V), CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V)] at h1
      exact sub_le_iff_le_add'.mp h1
    have l1 := L (w.A.primeDef_126 P (w.IsZmodEqPred2 J X')) (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (a α) (G α))
    have sqrtNormIntegralDef := L (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n s (Ê α)) (w.A.primeDef_126 P (w.IsZmodEqPred2 J' X))
    have core_arithmetic_le_lem_1308 := L (w.A.primeDef_126 P (w.IsZmodEqPred2 J' X)) (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n s (E α))
    rw [h_step_hyp_49560] at l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308
    rw [dist_comm] at sqrtNormIntegralDef
    have m1 := mul_le_mul_of_nonneg_left d1 matrix_linear_prop_lem_2316
    have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_left d2 matrix_linear_prop_lem_2316
    have abelian_heights_eq_lem_2914 := mul_le_mul_of_nonneg_left d3 matrix_linear_prop_lem_2316
    rw [h_step_hyp_17576]
    nlinarith only [l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, h_finrank_submodule_eq_hyp_2]
  have key := ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1578.convex_measure_prop_of_card_zmod_lem_16 w J' hX hq hN hV val_fld_5230 (w.IsZmodEqPred2 J X') zero_le_one hδ hP
  have hb : (Fintype.card σ : ℝ) * sc.e * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ≤ (Fintype.card σ : ℝ) * sc.e * sc.T :=
    mul_le_mul_of_nonneg_left (submodule_le_lem_172.trans hsq) (by positivity)
  have hp : 0 ≤ sc.e * sc.T * (Fintype.card σ : ℝ) := by positivity
  rw [h_step_hyp_17576] at key
  nlinarith only [key, hb, hp]

end Rat

end ArtinDedekindLSeries.PolynomialRingsNs50
