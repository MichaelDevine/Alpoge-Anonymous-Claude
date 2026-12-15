module

public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart4
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart10
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart17
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureEqPart4
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart38
import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

variable {A : MatrixLinearNs110}

theorem core_arithmetic_prop_of_prime_lem_60 (hI : IsArtinGaloisEqPred1330 A) (ℓ : Nat.Primes) {Γ h_step_hyp_39480 h_step_hyp_476 h_step_hyp_6318 h_step_hyp_3290 h_step_hyp_41606 : Type} [Fintype Γ] [AddCommGroup Γ]
    [Fintype h_step_hyp_39480] [Fintype h_step_hyp_476] [Fintype h_step_hyp_6318] [Fintype h_step_hyp_3290] [Fintype h_step_hyp_41606]
    (m : (towerBound → Γ) → A.M.F) (hm : ConvexMeasureStruct116 m) {s : ℝ≥0} (hle : Le m fun E => s • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 E)
    (hmp : ∀ E, MatrixLinearNs1134 E → CoreArithmeticNs3832 A (m E)) (IsAbelianHeightsLtPred32 : (towerBound → Γ) → A.M.F) (h_coeff_hyp_82 : Eqv IsAbelianHeightsLtPred32)
    (h_ne_zero_hyp_1232 : ∀ E, MatrixLinearNs1134 E → (IsAbelianHeightsLtPred32 E).integrable_integral_eq_of_tendsto_lem = 0)
    (Z : towerBound → Γ) (G : towerBound → h_step_hyp_39480) (Y₀ : towerBound → h_step_hyp_476) (U : towerBound → h_step_hyp_6318) (IsArtinGaloisLtPred22 : towerBound → h_step_hyp_3290) (W : towerBound → h_step_hyp_41606)
    (h_step_hyp_48068 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z (mvpoly_poly_eq_lem_28 G Y₀))) (hZU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 IsArtinGaloisLtPred22 W)))) (h_le_hyp_15224 : IsConvexMeasureEqPred184 U G)
    (h_step_hyp_5208 : IsConvexMeasureEqPred184 IsArtinGaloisLtPred22 (mvpoly_poly_eq_lem_28 G Y₀)) (hW : IsConvexMeasureEqPred184 W (mvpoly_poly_eq_lem_28 G Y₀))
    {combinatoricsGraphDef_120 e₀ h_eq_hyp_7200 h_eq_hyp_6896 h_eq_hyp_5420 : A.M.F} (heU : ConvexMeasureConeNs2 U combinatoricsGraphDef_120) (he₀ : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22) e₀) (h_step_hyp_23988 : ConvexMeasureConeNs2 IsArtinGaloisLtPred22 h_eq_hyp_7200)
    (h_mem_hyp_4118 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 IsArtinGaloisLtPred22 W) h_eq_hyp_6896) (h_step_hyp_39666 : ConvexMeasureConeNs2 G h_eq_hyp_5420) (h_le_hyp_13544 : combinatoricsGraphDef_120.integrable_integral_eq_of_tendsto_lem = 0) (h_le_hyp_13278 : e₀.integrable_integral_eq_of_tendsto_lem = 0)
    (h_step_hyp_52314 : h_eq_hyp_7200.integrable_integral_eq_of_tendsto_lem = 0) (h_step_hyp_6496 : h_eq_hyp_6896.integrable_integral_eq_of_tendsto_lem = 0) (h_step_hyp_12904 : h_eq_hyp_5420.integrable_integral_eq_of_tendsto_lem = 0)
    (κ : h_step_hyp_6318 × h_step_hyp_3290 → Γ) (κ' : h_step_hyp_39480 → Γ) (σ : convexMeasureDef_312) (h_step_hyp_32206 : convex_measure_eq_lem_1760 σ Z = Z) (h_step_hyp_23708 : convex_measure_eq_lem_1760 σ U = U) (h_step_hyp_30960 : convex_measure_eq_lem_1760 σ W = W)
    (h_zmod_eq_hyp_50 : σ • h_eq_hyp_7200 = h_eq_hyp_6896) {η γ₁ γ₂ o o' ϱ : ℝ}
    (hη : dist ((A.pl ℓ).nu_2 (combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_7200)) ((A.pl ℓ).nu_2 (e₀ ⊞₂ h_eq_hyp_7200)) ≤ η)
    (h_mem_hyp_1934 : γ₁ ≤ tensorLiouvilleDef_126 (IsAbelianHeightsLtPred32 fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)) ((e₀ ⊞₂ h_eq_hyp_7200) ⊞₂ m Z))
    (ho : dist (IsAbelianHeightsLtPred32 (convex_measure_eq_lem_1760 σ fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 W)
      (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 W) ≤ o)
    (ho' : dist h_eq_hyp_6896 h_eq_hyp_5420 ≤ o') (h_step_hyp_56032 : ∀ B : WittSubspaceNs122, B.Is W → -γ₂ ≤ tensorLiouvilleDef_126 h_eq_hyp_6896 (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210))
    (h_lt_hyp_82 : norm_integral_eq_of_measurable_lem ((combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_6896) ⊞₂ m Z) ≤ ϱ) :
    γ₁ - γ₂ - norm_integral_eq_of_measurable_lem (IsAbelianHeightsLtPred32 fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)) * (η + o') - o * ϱ ≤
      (A.pl ℓ).b (IsAbelianHeightsLtPred32 fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))
        ((A.pl ℓ).nu_2 (m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_5420) ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 G))) := by
  classical
  obtain ⟨h_step_hyp_21332, h_ne_zero_hyp_1634, h_le_hyp_15208⟩ := convex_measure_iff_lem_102.1 hZU
  obtain ⟨-, h_step_hyp_59642, h_step_hyp_57640⟩ := convex_measure_iff_lem_102.1 h_step_hyp_48068
  obtain ⟨h_det_hyp_70, -, -⟩ := convex_measure_iff_lem_102.1 h_step_hyp_59642
  have h_step_hyp_42866 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22) (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 IsArtinGaloisLtPred22 W)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1⟩
  have h_step_hyp_22668 : Indep Z (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22) := h_le_hyp_15208.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z) h_step_hyp_42866
  have h_step_hyp_26756 : Indep Z G := h_step_hyp_57640.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 G Y₀)
  obtain ⟨-, hYW, h_step_hyp_62736⟩ := convex_measure_iff_lem_102.1 h_ne_zero_hyp_1634
  obtain ⟨-, -, h_step_hyp_59478⟩ := convex_measure_iff_lem_102.1 hYW
  have h_step_hyp_34508 : Indep (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22) W := (Indep.convex_measure_eq_lem_18 h_step_hyp_62736 h_step_hyp_59478).1
  have hfr : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22) W) (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 IsArtinGaloisLtPred22 W)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  have h_step_hyp_30164 : Indep Z (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22) W) := h_le_hyp_15208.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z) hfr
  have h_step_hyp_46136 : Indep (mvpoly_poly_eq_lem_28 Z (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22)) W := (Indep.convex_measure_eq_lem_18 h_step_hyp_30164 h_step_hyp_34508).1
  obtain ⟨-, h_le_hyp_8298, -⟩ := convex_measure_iff_lem_102.1 hYW
  have h_step_hyp_39924 : Indep W (mvpoly_poly_eq_lem_28 Z (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22)) := h_step_hyp_46136.symm
  have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22) (mvpoly_poly_eq_lem_28 G Y₀) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h_le_hyp_15224 ω ω' h.1, h_step_hyp_5208 ω ω' (by simp [h.1, h.2])⟩
  let f : h_step_hyp_39480 × h_step_hyp_476 → Γ := fun c => if hc : ∃ ω, (G ω, Y₀ ω) = c then κ (U hc.choose, IsArtinGaloisLtPred22 hc.choose) else 0
  have hf : ∀ ω, κ (U ω, IsArtinGaloisLtPred22 ω) = f (G ω, Y₀ ω) := by
    intro ω
    have hc : ∃ ω', (G ω', Y₀ ω') = (G ω, Y₀ ω) := ⟨ω, rfl⟩
    dsimp only [f]
    rw [dif_pos hc]
    exact (congrArg κ (h_eq_hyp_9734 _ _ hc.choose_spec)).symm
  have h_coeff_eq_hyp_48 := Indep.wittSubspaceDef_454 h_step_hyp_21332 h_step_hyp_57640 (fun c => Equiv.addRight (f c))
  have h_step_hyp_33446 : (fun ω => Equiv.addRight (f (G ω, Y₀ ω)) (Z ω)) = (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)) := by
    funext ω; simp [hf ω]
  rw [h_step_hyp_33446] at h_coeff_eq_hyp_48
  obtain ⟨h_det_hyp_82, h_step_hyp_8656⟩ := h_coeff_eq_hyp_48
  have h_step_hyp_38976 : Indep (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)) G := h_step_hyp_8656.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 G Y₀)
  have h_eq_hyp_9766 := Indep.wittSubspaceDef_454 h_step_hyp_21332 h_step_hyp_26756 (fun c => Equiv.addRight (κ' c))
  obtain ⟨h_step_hyp_49382, h_step_hyp_46688⟩ := h_eq_hyp_9766
  have hy0 : (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))).integrable_integral_eq_of_tendsto_lem = 0 := h_ne_zero_hyp_1232 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)) h_det_hyp_82
  have h_step_hyp_50516 : ConvexMeasureConeNs2 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)) (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) := h_coeff_hyp_82.polynomial_rings_exists_lem h_det_hyp_82
  have h_mem_hyp_2948 : CoreArithmeticNs3832 A (m Z) := hmp Z h_step_hyp_21332
  have h_eq_zero_hyp_136 : (m Z).integrable_integral_eq_of_tendsto_lem = 0 := h_mem_hyp_2948.convex_measure_eq_zero_lem_854
  have h_step_hyp_9178 : ConvexMeasureConeNs2 Z (m Z) := hm.eqv.polynomial_rings_exists_lem h_step_hyp_21332
  have h_fin_place_prod_eq_hyp_2 : IsConvexMeasureEqPred184 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)) (mvpoly_poly_eq_lem_28 Z (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h; simp [h.1, h.2.1, h.2.2]
  have hvol : ∀ p : A.M.F, (A.pl ℓ).convex_measure_eq_lem_7024 ((A.pl ℓ).nu_2 p) = 0 := fun p => ((A.pl ℓ).abs_eq_zero_lem_218 p p).2.1
  have h_cont_hyp_52 : ∀ a p : A.M.F, a.integrable_integral_eq_of_tendsto_lem = 0 → p.integrable_integral_eq_of_tendsto_lem = 0 → tensorLiouvilleDef_126 a p ≤ (A.pl ℓ).b a ((A.pl ℓ).nu_2 p) := fun a p ha hp => by
    have := ((A.pl ℓ).convex_measure_eq_zero_lem_526 a p).1; rwa [core_arithmetic_eq_zero_lem_808 ha, core_arithmetic_eq_zero_lem_808 hp] at this
  have matrix_linear_eq_zero_lem_508 : ∀ a b : A.M.F, (a ⊞₂ b).integrable_integral_eq_of_tendsto_lem = a.integrable_integral_eq_of_tendsto_lem + b.integrable_integral_eq_of_tendsto_lem := fun a b => FilteredRingGrading.convex_measure_eq_lem_1062 a b
  have polynomial_rings_eq_lem_1442 : ((e₀ ⊞₂ h_eq_hyp_7200) ⊞₂ m Z).integrable_integral_eq_of_tendsto_lem = 0 := by simp only [matrix_linear_eq_zero_lem_508, matrix_linear_eq_zero_lem_508, h_le_hyp_13278, h_step_hyp_52314, h_eq_zero_hyp_136, add_zero, zero_add]
  have c1 : γ₁ ≤ (A.pl ℓ).b (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ((A.pl ℓ).nu_2 ((e₀ ⊞₂ h_eq_hyp_7200) ⊞₂ m Z)) := h_mem_hyp_1934.trans (h_cont_hyp_52 _ _ hy0 polynomial_rings_eq_lem_1442)
  have hp0 : (combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_7200).integrable_integral_eq_of_tendsto_lem = 0 := by simp only [matrix_linear_eq_zero_lem_508, h_le_hyp_13544, h_step_hyp_52314, add_zero, zero_add]
  have h_deriv_ne_zero_hyp_8 : (e₀ ⊞₂ h_eq_hyp_7200).integrable_integral_eq_of_tendsto_lem = 0 := by simp only [matrix_linear_eq_zero_lem_508, h_le_hyp_13278, h_step_hyp_52314, add_zero, zero_add]
  have hpf : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22) (combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_7200) :=
    (closed_abs_eq_lem_2 _).1.box _ (heU.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 U IsArtinGaloisLtPred22)) _ (h_step_hyp_23988.mono (CombinatoricsGraphNs104.inj_eq_lem_156 U IsArtinGaloisLtPred22))
  have h_step_hyp_48204 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22) (e₀ ⊞₂ h_eq_hyp_7200) :=
    (closed_abs_eq_lem_2 _).1.box _ he₀ _ (h_step_hyp_23988.mono (CombinatoricsGraphNs104.inj_eq_lem_156 U IsArtinGaloisLtPred22))
  obtain ⟨core_arithmetic_eq_zero_lem_70, hpz, h_step_hyp_4106⟩ := h_mem_hyp_2948
  have core_arithmetic_eq_lem_3242 : defect (A.pl ℓ) (m Z) (combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_7200) = 0 := by
    rw [← h_step_hyp_4106]; exact core_arithmetic_eq_zero_of_prime_lem hI ℓ h_step_hyp_22668 hpz (h_step_hyp_4106 ▸ h_step_hyp_9178) hpf hp0
  have has_deriv_eq_lem_62 : defect (A.pl ℓ) (m Z) (e₀ ⊞₂ h_eq_hyp_7200) = 0 := by
    rw [← h_step_hyp_4106]; exact core_arithmetic_eq_zero_of_prime_lem hI ℓ h_step_hyp_22668 hpz (h_step_hyp_4106 ▸ h_step_hyp_9178) h_step_hyp_48204 h_deriv_ne_zero_hyp_8
  have c2 : dist ((A.pl ℓ).nu_2 ((combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_7200) ⊞₂ m Z)) ((A.pl ℓ).nu_2 ((e₀ ⊞₂ h_eq_hyp_7200) ⊞₂ m Z)) ≤ η :=
    (core_arithmetic_le_lem_1112 (A.pl ℓ) hp0 h_deriv_ne_zero_hyp_8 h_eq_zero_hyp_136 core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62).trans hη
  have matrix_linear_eq_lem_12938 : γ₁ - norm_integral_eq_of_measurable_lem (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) * η ≤ (A.pl ℓ).b (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ((A.pl ℓ).nu_2 ((combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_7200) ⊞₂ m Z)) := by
    have h := abs_le_lem_266 (A.pl ℓ) hy0 (hvol ((combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_7200) ⊞₂ m Z)) (hvol ((e₀ ⊞₂ h_eq_hyp_7200) ⊞₂ m Z))
    have hn : 0 ≤ norm_integral_eq_of_measurable_lem (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) := convex_measure_eq_zero_lem_728 (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)))
    have := mul_le_mul_of_nonneg_left c2 hn
    linarith [abs_le.1 h]
  obtain ⟨B, h_mem_hyp_3230, h_mem_hyp_3366⟩ := h_le_hyp_8298.core_arithmetic_ne_zero_lem_424 h_step_hyp_39924
  have h_step_hyp_20840 : B.top A.toConvexMeasureNs210 = IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 W := WittSubspaceNs122.Is.top (W := A.toConvexMeasureNs210) h_mem_hyp_3230
  have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (B.top A.toConvexMeasureNs210) (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) := WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := A.toConvexMeasureNs210) B
  have hsum : B.top A.toConvexMeasureNs210 ⊞₂ B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210 = 0 := h_eq_hyp_3362
  have hsum' : B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210 ⊞₂ B.top A.toConvexMeasureNs210 = 0 := by rw [convex_measure_eq_lem_5090]; exact hsum
  have h_step_hyp_9624 : CoreArithmeticNs3832 A (B.top A.toConvexMeasureNs210) := h_step_hyp_20840 ▸ core_arithmetic_eq_lem_18084 h_mem_hyp_3230.core_arithmetic_eq_lem_236
  have h_step_hyp_5754 : CoreArithmeticNs3832 A (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) := core_arithmetic_eq_lem_6630 B
  have h_step_hyp_592 : (B.top A.toConvexMeasureNs210).integrable_integral_eq_of_tendsto_lem = 0 := h_step_hyp_9624.convex_measure_eq_zero_lem_854
  have h_eq_zero_hyp_42 : (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210).integrable_integral_eq_of_tendsto_lem = 0 := h_step_hyp_5754.convex_measure_eq_zero_lem_854
  have h_eq_hyp_2360 := WittSubspaceNs122.coreArithmeticDef_824 (W := A.toConvexMeasureNs210) B
  have hon := WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := A.toConvexMeasureNs210) B
  have hoff : ∀ p : A.M.F, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22)) p → B.MatrixLinearNs2764 A.toConvexMeasureNs210 p := fun p hp => ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (W := A.toConvexMeasureNs210) hp h_mem_hyp_3366
  have h_step_hyp_6114 : B.MatrixLinearNs2764 A.toConvexMeasureNs210 (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) := hoff (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) (h_step_hyp_50516.mono h_fin_place_prod_eq_hyp_2)
  have hyk := convex_measure_eq_zero_lem_976 h_eq_hyp_3362 ⟨h_eq_hyp_2360.1, hon.1⟩ ⟨h_eq_hyp_2360.2, hon.2⟩ h_step_hyp_6114
  set pt := (combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_7200) ⊞₂ m Z with h_step_hyp_26048
  have h_step_hyp_39500 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22)) pt :=
    (closed_abs_eq_lem_2 _).1.box _ (hpf.mono (CombinatoricsGraphNs104.inj_eq_lem_156 Z (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22))) _
      (h_step_hyp_9178.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 Z (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22)))
  have h_step_hyp_42188 : pt.integrable_integral_eq_of_tendsto_lem = 0 := by simp only [h_step_hyp_26048, matrix_linear_eq_zero_lem_508, h_le_hyp_13544, h_step_hyp_52314, h_eq_zero_hyp_136, add_zero, zero_add]
  have h_eq_hyp_5832 := convex_measure_eq_zero_lem_976 h_eq_hyp_3362 ⟨h_eq_hyp_2360.1, hon.1⟩ ⟨h_eq_hyp_2360.2, hon.2⟩ (hoff pt h_step_hyp_39500)
  have d1 : (A.pl ℓ).b (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ((A.pl ℓ).nu_2 pt) + (A.pl ℓ).b (B.top A.toConvexMeasureNs210) ((A.pl ℓ).nu_2 pt) ≤ (A.pl ℓ).b ((IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ⊞₂ B.top A.toConvexMeasureNs210) ((A.pl ℓ).nu_2 pt) :=
    core_arithmetic_le_lem_3628 (A.pl ℓ) hy0 h_step_hyp_592 h_eq_zero_hyp_42 hsum (h_step_hyp_9624.core_arithmetic_eq_of_prime_lem_50 hI ℓ h_step_hyp_5754)
      (by rw [convex_measure_eq_lem_500, hyk.2.1, convex_measure_eq_lem_500, hyk.2.2]; ring) (hvol pt)
  have d2 : 0 ≤ (A.pl ℓ).b (B.top A.toConvexMeasureNs210) ((A.pl ℓ).nu_2 pt) := by
    have := h_cont_hyp_52 _ _ h_step_hyp_592 h_step_hyp_42188; rwa [h_eq_hyp_5832.2.1] at this
  have combinatoricsGraphDef_634 : γ₁ - norm_integral_eq_of_measurable_lem (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) * η ≤ (A.pl ℓ).b ((IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ⊞₂ B.top A.toConvexMeasureNs210) ((A.pl ℓ).nu_2 pt) := by linarith
  set mvpoly_poly_eq_zero_lem_82 := (combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_6896) ⊞₂ m Z with h_step_hyp_24800
  have h_step_hyp_19732 : σ • pt = mvpoly_poly_eq_zero_lem_82 := by
    rw [h_step_hyp_26048, h_step_hyp_24800, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, heU σ h_step_hyp_23708, h_zmod_eq_hyp_50, h_step_hyp_9178 σ h_step_hyp_32206]
  have h_step_hyp_11542 : σ • ((IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ⊞₂ B.top A.toConvexMeasureNs210) = IsAbelianHeightsLtPred32 (convex_measure_eq_lem_1760 σ (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ⊞₂ B.top A.toConvexMeasureNs210 := by
    rw [convex_measure_eq_lem_3814, h_coeff_hyp_82 σ (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)) h_det_hyp_82, h_step_hyp_20840, convex_measure_eq_lem_5350 (W := A.toConvexMeasureNs210) σ h_mem_hyp_3230.core_arithmetic_eq_lem_236, h_step_hyp_30960]
  have combinatoricsGraphDef_290 : γ₁ - norm_integral_eq_of_measurable_lem (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) * η ≤ (A.pl ℓ).b (IsAbelianHeightsLtPred32 (convex_measure_eq_lem_1760 σ (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ⊞₂ B.top A.toConvexMeasureNs210) ((A.pl ℓ).nu_2 mvpoly_poly_eq_zero_lem_82) := by
    have h := A.convex_measure_eq_lem_3856 ℓ σ pt ((IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ⊞₂ B.top A.toConvexMeasureNs210) ((A.pl ℓ).nu_2 pt)
    rw [← ConvexMeasureNs210.convex_measure_eq_lem_14, ← ConvexMeasureNs210.convex_measure_eq_lem_14, h_step_hyp_19732, h_step_hyp_11542] at h
    rw [h.1, h.2]; exact combinatoricsGraphDef_634
  have h_step_hyp_32226 : mvpoly_poly_eq_zero_lem_82.integrable_integral_eq_of_tendsto_lem = 0 := by simp only [h_step_hyp_24800, matrix_linear_eq_zero_lem_508, matrix_linear_eq_zero_lem_508, h_le_hyp_13544, h_step_hyp_6496, h_eq_zero_hyp_136, add_zero, zero_add]
  have h_eq_zero_hyp_46 : (IsAbelianHeightsLtPred32 (convex_measure_eq_lem_1760 σ (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω)))).integrable_integral_eq_of_tendsto_lem = 0 := h_ne_zero_hyp_1232 _ (h_det_hyp_82.convex_measure_eq_lem_1760 σ)
  have polynomial_rings_prop_lem_1164 : γ₁ - norm_integral_eq_of_measurable_lem (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) * η - o * ϱ ≤ (A.pl ℓ).b ((IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ⊞₂ B.top A.toConvexMeasureNs210) ((A.pl ℓ).nu_2 mvpoly_poly_eq_zero_lem_82) := by
    have h := abs_le_lem_404 (A.pl ℓ) (y := IsAbelianHeightsLtPred32 (convex_measure_eq_lem_1760 σ (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ⊞₂ B.top A.toConvexMeasureNs210) (y' := (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ⊞₂ B.top A.toConvexMeasureNs210) (by simp only [matrix_linear_eq_zero_lem_508, h_eq_zero_hyp_46, h_step_hyp_592, add_zero, zero_add]) (by simp only [matrix_linear_eq_zero_lem_508, hy0, h_step_hyp_592, add_zero, zero_add]) (hvol mvpoly_poly_eq_zero_lem_82)
    have hd : dist ((A.pl ℓ).nu_2 mvpoly_poly_eq_zero_lem_82) Chain2.o = norm_integral_eq_of_measurable_lem mvpoly_poly_eq_zero_lem_82 := by rw [(A.pl ℓ).abs_eq_zero_lem_38, core_arithmetic_eq_zero_lem_808 h_step_hyp_32226]
    have h_le_hyp_1724 : 0 ≤ o := dist_nonneg.trans ho
    have hdist : dist (IsAbelianHeightsLtPred32 (convex_measure_eq_lem_1760 σ (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ⊞₂ B.top A.toConvexMeasureNs210) ((IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ⊞₂ B.top A.toConvexMeasureNs210) ≤ o := by rw [h_step_hyp_20840]; exact ho
    have := mul_le_mul hdist (hd ▸ h_lt_hyp_82) dist_nonneg h_le_hyp_1724
    linarith [abs_le.1 h]
  have coreArithmeticDef_1500 : CoreArithmeticNs3666.ConvexMeasureNs1122 (B.top A.toConvexMeasureNs210) (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) := (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_44 h_eq_hyp_3362).1 (WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 (W := A.toConvexMeasureNs210) h_step_hyp_6114)
  have h_step_hyp_13770 : CoreArithmeticNs3666.ConvexMeasureNs1122 (B.top A.toConvexMeasureNs210) (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) ((IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ⊞₂ B.top A.toConvexMeasureNs210) := CoreArithmeticNs3666.ConvexMeasureNs1122.box hsum coreArithmeticDef_1500 (CoreArithmeticNs3666.convex_measure_eq_lem_1828 hsum)
  have hkx := (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 h_eq_hyp_3362 ((IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ⊞₂ B.top A.toConvexMeasureNs210)).1 ((FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_44 h_eq_hyp_3362).2 h_step_hyp_13770)
  have g1 : (A.pl ℓ).b ((IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ⊞₂ B.top A.toConvexMeasureNs210) ((A.pl ℓ).nu_2 mvpoly_poly_eq_zero_lem_82) + (A.pl ℓ).b (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) ((A.pl ℓ).nu_2 mvpoly_poly_eq_zero_lem_82) ≤ (A.pl ℓ).b (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ((A.pl ℓ).nu_2 mvpoly_poly_eq_zero_lem_82) := by
    have h := core_arithmetic_le_lem_3628 (A.pl ℓ) (x := (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ⊞₂ B.top A.toConvexMeasureNs210) (by simp only [matrix_linear_eq_zero_lem_508, hy0, h_step_hyp_592, add_zero, zero_add]) h_eq_zero_hyp_42 h_step_hyp_592 hsum' (h_step_hyp_5754.core_arithmetic_eq_of_prime_lem_50 hI ℓ h_step_hyp_9624)
      (by linarith) (hvol mvpoly_poly_eq_zero_lem_82)
    rwa [CoreArithmeticNs3666.ConvexMeasureNs1122.witt_subspace_prop_lem_2 hsum coreArithmeticDef_1500] at h
  have h_step_hyp_62196 : ∀ p : A.M.F, ConvexMeasureConeNs2 U p → ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22)) p := fun p hp =>
    hp.mono (fun ω ω' h => CombinatoricsGraphNs104.convex_measure_eq_lem_7102 U IsArtinGaloisLtPred22 ω ω' (CombinatoricsGraphNs104.inj_eq_lem_156 Z (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22) ω ω' h))
  have h_mem_hyp_2372 := convex_measure_eq_zero_lem_976 h_eq_hyp_3362 ⟨h_eq_hyp_2360.1, hon.1⟩ ⟨h_eq_hyp_2360.2, hon.2⟩ (hoff combinatoricsGraphDef_120 (h_step_hyp_62196 combinatoricsGraphDef_120 heU))
  have artin_galois_eq_lem_8704 := convex_measure_eq_zero_lem_976 h_eq_hyp_3362 ⟨h_eq_hyp_2360.1, hon.1⟩ ⟨h_eq_hyp_2360.2, hon.2⟩
    (hoff (m Z) (h_step_hyp_9178.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 Z (mvpoly_poly_eq_lem_28 U IsArtinGaloisLtPred22))))
  have g2 : -γ₂ ≤ (A.pl ℓ).b (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) ((A.pl ℓ).nu_2 mvpoly_poly_eq_zero_lem_82) := by
    have h1 := h_cont_hyp_52 _ _ h_eq_zero_hyp_42 h_step_hyp_32226
    have h2 := convex_measure_le_lem_3684 (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) (combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_6896) (m Z)
    have h3 := convex_measure_le_lem_3684 (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) combinatoricsGraphDef_120 h_eq_hyp_6896
    have h4 := h_step_hyp_56032 B h_mem_hyp_3230
    rw [convex_measure_eq_lem_500] at h4
    rw [h_mem_hyp_2372.2.2] at h3; rw [artin_galois_eq_lem_8704.2.2] at h2
    linarith
  have matrix_linear_prop_lem_1382 : γ₁ - γ₂ - norm_integral_eq_of_measurable_lem (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) * η - o * ϱ ≤ (A.pl ℓ).b (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ((A.pl ℓ).nu_2 mvpoly_poly_eq_zero_lem_82) := by linarith
  set h_eq_hyp_1826 := (combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_5420) ⊞₂ m Z with h_step_hyp_49818
  have h_step_hyp_32872 : h_eq_hyp_1826.integrable_integral_eq_of_tendsto_lem = 0 := by simp only [h_step_hyp_49818, matrix_linear_eq_zero_lem_508, matrix_linear_eq_zero_lem_508, h_le_hyp_13544, h_step_hyp_12904, h_eq_zero_hyp_136, add_zero, zero_add]
  have matrix_linear_prop_lem_1058 : γ₁ - γ₂ - norm_integral_eq_of_measurable_lem (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) * (η + o') - o * ϱ ≤ (A.pl ℓ).b (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) ((A.pl ℓ).nu_2 h_eq_hyp_1826) := by
    have h := abs_le_lem_266 (A.pl ℓ) hy0 (hvol mvpoly_poly_eq_zero_lem_82) (hvol h_eq_hyp_1826)
    have hν : dist ((A.pl ℓ).nu_2 mvpoly_poly_eq_zero_lem_82) ((A.pl ℓ).nu_2 h_eq_hyp_1826) ≤ dist mvpoly_poly_eq_zero_lem_82 h_eq_hyp_1826 := by
      have := ((A.pl ℓ).abs_eq_zero_lem_218 mvpoly_poly_eq_zero_lem_82 h_eq_hyp_1826).1; rwa [core_arithmetic_eq_zero_lem_808 h_step_hyp_32226, core_arithmetic_eq_zero_lem_808 h_step_hyp_32872] at this
    have hd : dist mvpoly_poly_eq_zero_lem_82 h_eq_hyp_1826 ≤ o' := by
      have h1 := convex_measure_eq_lem_7224 (combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_6896) (m Z) (combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_5420) (m Z)
      have h2 := convex_measure_eq_lem_7224 combinatoricsGraphDef_120 h_eq_hyp_6896 combinatoricsGraphDef_120 h_eq_hyp_5420
      simp only [dist_self] at h1 h2
      linarith
    have := mul_le_mul_of_nonneg_left (hν.trans hd) (convex_measure_eq_zero_lem_728 (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))))
    linarith [abs_le.1 h]
  obtain ⟨B', h_step_hyp_15660, h_step_hyp_13976⟩ := h_det_hyp_70.core_arithmetic_ne_zero_lem_424 h_step_hyp_26756.symm
  have h_step_hyp_22408 : B'.top A.toConvexMeasureNs210 = IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 G := WittSubspaceNs122.Is.top (W := A.toConvexMeasureNs210) h_step_hyp_15660
  have h_step_hyp_928 : FilteredRingGrading.ConvexMeasureShiftNs (B'.top A.toConvexMeasureNs210) (B'.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) := WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := A.toConvexMeasureNs210) B'
  have h_eq_hyp_1790 : s • B'.top A.toConvexMeasureNs210 ⊞₂ s • B'.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210 = 0 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_706 h_step_hyp_928 s
  have h_step_hyp_41380 : CoreArithmeticNs3832 A (B'.top A.toConvexMeasureNs210) := h_step_hyp_22408 ▸ core_arithmetic_eq_lem_18084 h_step_hyp_15660.core_arithmetic_eq_lem_236
  have h_step_hyp_4024 : CoreArithmeticNs3832 A (B'.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) := core_arithmetic_eq_lem_6630 B'
  have ha : ConvexMeasureConeNs2 G (combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_5420) := (closed_abs_eq_lem_2 _).1.box _ (heU.mono h_le_hyp_15224) _ h_step_hyp_39666
  have hpa : CoreArithmeticNs3666.ConvexMeasureNs1122 (B'.top A.toConvexMeasureNs210) (B'.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) (combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_5420) :=
    (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_44 h_step_hyp_928).1 (WittSubspaceNs122.convex_measure_eq_lem_4804 (W := A.toConvexMeasureNs210) (ConvexMeasureConeNs2.on ha (le_of_eq (Eq.symm h_step_hyp_15660))))
  have matrix_linear_eq_lem_7668 : CoreArithmeticNs3666.ConvexMeasureNs1122 (B'.top A.toConvexMeasureNs210) (B'.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) (m Z) :=
    (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_44 h_step_hyp_928).1 (WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 (W := A.toConvexMeasureNs210) (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (W := A.toConvexMeasureNs210) h_step_hyp_9178 h_step_hyp_13976))
  have h_eq_hyp_3098 := (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 h_step_hyp_928 h_eq_hyp_1826).1 ((FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_44 h_step_hyp_928).2 (CoreArithmeticNs3666.ConvexMeasureNs1122.box h_step_hyp_928 hpa matrix_linear_eq_lem_7668))
  have h_mem_hyp_3566 := core_arithmetic_le_lem_2494 (A.pl ℓ) h_step_hyp_32872 (by rw [FilteredRingGrading.integral_le_lem_12, h_step_hyp_41380.convex_measure_eq_zero_lem_854, mul_zero])
    (by rw [FilteredRingGrading.integral_le_lem_12, h_step_hyp_4024.convex_measure_eq_zero_lem_854, mul_zero]) hy0 h_eq_hyp_1790
    ((h_step_hyp_41380.smul s).core_arithmetic_eq_of_prime_lem_50 hI ℓ (h_step_hyp_4024.smul s))
    (by rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, ← mul_add, h_eq_hyp_3098, mul_zero])
  have h_step_hyp_49996 : tensorLiouvilleDef_126 (IsAbelianHeightsLtPred32 (fun ω => Z ω + κ (U ω, IsArtinGaloisLtPred22 ω))) (s • B'.top A.toConvexMeasureNs210) = 0 := by
    rw [convex_measure_eq_lem_5064, h_step_hyp_22408, convex_measure_eq_zero_lem_192 h_step_hyp_38976 (convex_measure_eq_lem_3976 hy0) h_step_hyp_50516 (convex_measure_eq_lem_6708 (W := A.toConvexMeasureNs210) h_step_hyp_15660.core_arithmetic_eq_lem_236), mul_zero]
  have hc : ConvexMeasureConeNs2 G (s • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 G) := (closed_abs_eq_lem_2 _).1.smul s _ (convex_measure_eq_lem_6708 (W := A.toConvexMeasureNs210) h_step_hyp_15660.core_arithmetic_eq_lem_236)
  have h_step_hyp_50922 : MatrixLinearNs1134 (fun ω => Z ω + κ' (G ω)) := h_step_hyp_49382
  have h_step_hyp_3084 : Indep (fun ω => Z ω + κ' (G ω)) G := h_step_hyp_46688
  have h_step_hyp_22906 : ConvexMeasureConeNs14 (m Z) := convex_measure_eq_lem_3976 h_eq_zero_hyp_136
  have h_eq_zero_hyp_26 : (m fun ω => Z ω + κ' (G ω)).integrable_integral_eq_of_tendsto_lem = 0 := (hmp _ h_step_hyp_50922).convex_measure_eq_zero_lem_854
  have e1 : h_eq_hyp_1826 ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 G = m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_5420) ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 G) := by
    have n1 := (convex_measure_eq_lem_3186 h_step_hyp_26756 h_step_hyp_22906 h_step_hyp_9178 ha hc).2
    have polynomial_rings_not_lem_24 := (convex_measure_eq_lem_3186 h_step_hyp_26756 h_step_hyp_22906 h_step_hyp_9178 hc ha).2
    have convexMeasureDef_106 := (convex_measure_eq_lem_3186 h_step_hyp_3084 (convex_measure_eq_lem_3976 h_eq_zero_hyp_26) (hm.eqv.polynomial_rings_exists_lem h_step_hyp_50922) hc ha).2
    have polynomial_rings_le_lem_1608 := convex_measure_eq_lem_4232 hm.eqv hle h_step_hyp_21332 h_step_hyp_26756 κ'
    rw [h_step_hyp_49818, convex_measure_eq_lem_5090 (combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_5420) (m Z), ← n1, convex_measure_eq_lem_5090 (combinatoricsGraphDef_120 ⊞₂ h_eq_hyp_5420), polynomial_rings_not_lem_24, ← polynomial_rings_le_lem_1608, ← convexMeasureDef_106]
  rw [h_step_hyp_22408, e1] at h_mem_hyp_3566
  rw [h_step_hyp_22408] at h_step_hyp_49996
  linarith

end AnalyticZeroFree
