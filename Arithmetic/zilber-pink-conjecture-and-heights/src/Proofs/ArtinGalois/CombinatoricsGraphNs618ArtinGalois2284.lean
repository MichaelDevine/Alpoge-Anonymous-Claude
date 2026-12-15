module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureMem
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbsEq290
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Abs476

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem CombinatoricsGraphNs232.artin_galois_prop_lem_2284 (sc sc₁ : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ] [DecidableEq κ]
    {Lp : ℕ} (scheme_eq_lem_284 : κ → TowerConstants g Lp) (iA artinGaloisDef_970 : κ → ℕ) {m0 v₁ q : ℕ} {M v' sumDef_204 : κ → ℕ} [NeZero m0]
    [∀ k, NeZero (M k)] [NeZero v₁] [∀ k, NeZero (v' k)] [∀ k, NeZero (sumDef_204 k)] [NeZero q]
    (hA : ∀ k, sumDef_204 k = m0 * M k * v₁) (hq : ∀ k, q = sumDef_204 k * v' k)
    (prop_fld_1008 : ∀ k, w.ConvexMeasureNs1206 sc₁ 1 (sumDef_204 k) (g.sumDef_520 (iA k) (artinGaloisDef_970 k))) (JB : ∀ k, w.ConvexMeasureNs1206 sc σ q ((scheme_eq_lem_284 k).IsSumLtPred4 (iA k)))
    (J : ∀ k, w.PolynomialRingsNs1196 sc (M k) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA k) (artinGaloisDef_970 k)) ((scheme_eq_lem_284 k).convexMeasureDef_840 (iA k)) τ').convex_measure_eq_lem_2594))
    {ρ : ℝ}
    (h_step_hyp_49442 : ∀ k (Y : towerBound → convexMeasureDef_696 w.D q), MatrixLinearNs1134 Y →
      dist (((prop_fld_1008 k).Y (fun o => IsZmodZmodLePred (sumDef_204 k) (Y o)) ⊞₂ ((JB k).Y Y ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => zmodDef_248 (sumDef_204 k) (v' k) (Y o)))) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => zmodDef_24 m0 (M k) v₁ (sumDef_204 k) (Y o)))
        (w.mvpoly_poly_matrix_eq_lem_62 (J k) (fun o => zmodDef_256 m0 (M k) (Y o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => zmodDef_220 m0 (M k) (v₁ * v' k) (Y o))) ≤ ρ)
    (X : κ → towerBound → convexMeasureDef_696 w.D q) (hX : MatrixLinearNs1134 fun o k => X k o) :
    dist ((w.IsZmodEqPred2 prop_fld_1008 (fun k o => IsZmodZmodLePred (sumDef_204 k) (X k o)) ⊞₂
          (w.IsZmodEqPred2 JB X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => zmodDef_248 (sumDef_204 k) (v' k) (X k o)))) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => zmodDef_24 m0 (M k) v₁ (sumDef_204 k) (X k o)))
      (w.artinGaloisDef_958 J (fun k o => zmodDef_256 m0 (M k) (X k o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => zmodDef_220 m0 (M k) (v₁ * v' k) (X k o))) ≤
      ρ * Real.sqrt (Fintype.card κ) := by
  classical
  obtain ⟨h_det_hyp_82, h_step_hyp_38152⟩ := convex_measure_iff_lem_316.1 hX
  have hcone : ∀ k, ConvexMeasureConeNs22 (absDef_476 w.toConvexMeasureReductionNs (X k)) := fun k => core_arithmetic_mem_lem_642 w.toConvexMeasureReductionNs (X k)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ k, MatrixLinearNs1134 (fun o => IsZmodZmodLePred (sumDef_204 k) (X k o)) := fun k =>
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (core_arithmetic_eq_lem_20604 (hA k) (hq k) (h_det_hyp_82 k))
  have hmid : ∀ k, MatrixLinearNs1134 (fun o => zmodDef_256 m0 (M k) (X k o)) := fun k =>
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (core_arithmetic_eq_lem_24992 (hA k) (hq k) (h_det_hyp_82 k))
  have matrix_eq_lem_2288 : ∀ k, (prop_fld_1008 k).Y (fun o => IsZmodZmodLePred (sumDef_204 k) (X k o)) ∈ absDef_476 w.toConvexMeasureReductionNs (X k) := fun k =>
    ⟨((prop_fld_1008 k).fix _ (polynomial_rings_le_of_mvpoly_poly_lem_152 k)).mono (fun o o' h => congrArg (IsZmodZmodLePred (sumDef_204 k)) h), (prop_fld_1008 k).coreArithmeticDef_824 _ (polynomial_rings_le_of_mvpoly_poly_lem_152 k)⟩
  have hfb : ∀ k, (JB k).Y (X k) ∈ absDef_476 w.toConvexMeasureReductionNs (X k) := fun k =>
    ⟨(JB k).fix _ (h_det_hyp_82 k), (JB k).coreArithmeticDef_824 _ (h_det_hyp_82 k)⟩
  have h_step_hyp_45158 : ∀ k {Δ : Type} (f : convexMeasureDef_696 w.D q → Δ), IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => f (X k o)) ∈ absDef_476 w.toConvexMeasureReductionNs (X k) :=
    fun k Δ f => ⟨(convex_measure_eq_lem_6708 (W := w.W) ((h_step_hyp_38152.1 k).comp f)).mono (fun o o' h => congrArg f h),
      convex_measure_eq_lem_3042 (W := w.W) ((h_step_hyp_38152.1 k).comp f)⟩
  have hfm : ∀ k, w.mvpoly_poly_matrix_eq_lem_62 (J k) (fun o => zmodDef_256 m0 (M k) (X k o)) ∈ absDef_476 w.toConvexMeasureReductionNs (X k) := fun k =>
    (hcone k).core_arithmetic_prop_lem_1546 (s := Finset.univ) (u := fun τ' => (J k τ').Y (fun o => zmodDef_256 m0 (M k) (X k o)))
      (fun τ' _ => ⟨((J k τ').fix _ (hmid k)).mono (fun o o' h => congrArg (zmodDef_256 m0 (M k)) h), (J k τ').coreArithmeticDef_824 _ (hmid k)⟩)
  have hind : ∀ {Δ : κ → Type} (f : ∀ k, convexMeasureDef_696 w.D q → Δ k), CombinatoricsGraphNs454 (fun k o => f k (X k o)) := fun f =>
    _root_.AnalyticZeroFree.CombinatoricsGraphNs454.combinatorics_graph_prop_lem_496 h_step_hyp_38152 (fun k o o' h => congrArg (f k) h)
  have prod_prop_lem : ∀ {Δ : κ → Type} (f : ∀ k, convexMeasureDef_696 w.D q → Δ k),
      IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => f k (X k o)) = core_arithmetic_prop_lem_1546 Finset.univ (fun k => IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => f k (X k o))) := fun f =>
    (artin_galois_eq_lem_10080 w.toConvexMeasureReductionNs (V := fun k o => f k (X k o)) (hind f) (fun k => (h_step_hyp_38152.1 k).comp (f k))).symm
  rw [prod_prop_lem (fun k x => zmodDef_248 (sumDef_204 k) (v' k) x), prod_prop_lem (fun k x => zmodDef_24 m0 (M k) v₁ (sumDef_204 k) x),
    prod_prop_lem (fun k x => zmodDef_220 m0 (M k) (v₁ * v' k) x)]
  unfold CombinatoricsGraphNs232.IsZmodEqPred2 CombinatoricsGraphNs232.artinGaloisDef_958
  have hT := fun k => h_step_hyp_45158 k (zmodDef_248 (sumDef_204 k) (v' k))
  have hC := fun k => h_step_hyp_45158 k (zmodDef_24 m0 (M k) v₁ (sumDef_204 k))
  have hR := fun k => h_step_hyp_45158 k (zmodDef_220 m0 (M k) (v₁ * v' k))
  have h_le_hyp_9770 := fun k => (hcone k).box _ (hfb k) _ (hT k)
  have h_eq_hyp_120 := fun k => (hcone k).box _ (matrix_eq_lem_2288 k) _ (h_le_hyp_9770 k)
  rw [artin_galois_eq_lem_5700 w.toConvexMeasureReductionNs h_step_hyp_38152 _ _ hfb hT, artin_galois_eq_lem_5700 w.toConvexMeasureReductionNs h_step_hyp_38152 _ _ matrix_eq_lem_2288 h_le_hyp_9770,
    artin_galois_eq_lem_5700 w.toConvexMeasureReductionNs h_step_hyp_38152 _ _ h_eq_hyp_120 hC, artin_galois_eq_lem_5700 w.toConvexMeasureReductionNs h_step_hyp_38152 _ _ hfm hR]
  have hsq := sum_eq_lem_2044 w.toConvexMeasureReductionNs h_step_hyp_38152 _ _ (fun k => (hcone k).box _ (h_eq_hyp_120 k) _ (hC k))
    (fun k => (hcone k).box _ (hfm k) _ (hR k))
  have hk := fun k => h_step_hyp_49442 k (X k) (h_det_hyp_82 k)
  rcases isEmpty_or_nonempty κ with he | coeff_ne_zero_of_val_lem
  · have h0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hsq.trans (by simp))
    rw [h0]; simp
  · obtain ⟨k₀⟩ := coeff_ne_zero_of_val_lem
    have hρ : 0 ≤ ρ := le_trans dist_nonneg (hk k₀)
    have hle := hsq.le.trans (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
    rw [mul_comm ρ]
    calc _ = Real.sqrt (dist _ _ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (Fintype.card κ * ρ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (Fintype.card κ) * ρ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ]

end AnalyticZeroFree.Field.Quantitative
