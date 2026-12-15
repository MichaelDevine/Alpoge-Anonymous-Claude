module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmetic2646
import Proofs.ConvexMeasure.IndepFramesSurjective

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs604
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem integral_eq_lem_210 {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m, m ≠ 0 → a m = 0) {n : ℕ} (hn : 1 ≤ n) :
    IsPrimeSumIntegralNeZeroPred n a = ∫ μ in Set.Ioi (0 : ℝ), (a 0 μ : ℝ) / μ := by
  unfold IsPrimeSumIntegralNeZeroPred
  refine Finset.sum_eq_single 0 (fun m _ hm => ?_) (fun h => absurd (Finset.mem_range.2 (by omega)) h)
  simp [ha m hm]

private theorem artin_galois_eq_lem_8850 (g : CoreArithmeticNs2422) (iA : ℕ) (Q : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    IsPrimeSumIntegralNeZeroPred n (IsLogExpNeZeroPred g iA Q) = IsPrimeSumIntegralNeZeroPred 1 (IsLogExpNeZeroPred g iA Q) := by
  have ha : ∀ m, m ≠ 0 → IsLogExpNeZeroPred g iA Q m = 0 := fun m hm => by
    funext μ
    simp [IsLogExpNeZeroPred, CoreArithmeticNs2422.sumDef_520, hm]
  rw [integral_eq_lem_210 ha hn, integral_eq_lem_210 ha le_rfl]

private theorem artin_galois_prop_lem_2906 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α} (h : CombinatoricsGraphNs454 Z)
    {j k : σ} (hjk : j ≠ k) : Indep (Z j) (Z k) := by
  obtain ⟨g, I, hd, h_lin_indep_not_hyp⟩ := h.disjoint_exists_lem_48
  have h' := (convex_measure_prop_of_disjoint_lem_2 (h_lin_indep_not_hyp j) (h_lin_indep_not_hyp k) (hd hjk)).convex_measure_eq_lem_1760 g⁻¹
  have e : ∀ {Θ : Type} (Y : towerBound → Θ), convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 g Y) = Y := fun Y => by
    simpa using CombinatoricsGraphNs104.convex_measure_eq_lem_930 g⁻¹ Y
  rwa [e, e] at h'

theorem artin_galois_le_lem_3744 {w : CombinatoricsGraphNs232 L} {c₂ cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.ConvexMeasureNs1540 N) (CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)) (hL : MatrixLinearNs1134 (fun o α => CoreArithmeticNs428 α o)) (α : κ) :
    IsPrimeSumIntegralNeZeroPred 1 (IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)) - (sc.T ^ 5)⁻¹ ≤ tensorLiouvilleDef_126 (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428) (IsMvpolyPolyIdealEqZeroPred12 w.W (CoreArithmeticNs428 α)) := by
  classical
  haveI : w.W.IsDense := Ext.artin_galois_eq_lem_1964 _
  obtain ⟨Λ, matrix_linear_exists_lem_288, -⟩ := K.good κ N id Function.injective_id hN
  have h_step_hyp_36812 : K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428 = Λ.IsConvexMeasureExistsPred2 CoreArithmeticNs428 := (matrix_linear_exists_lem_288 CoreArithmeticNs428 hL).symm
  have hU := convex_measure_iff_lem_316.1 hL
  have hsum : ∑ γ, tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W (CoreArithmeticNs428 α)) (Λ.part γ (CoreArithmeticNs428 γ)) ≤ tensorLiouvilleDef_126 (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428) (IsMvpolyPolyIdealEqZeroPred12 w.W (CoreArithmeticNs428 α)) := by
    rw [h_step_hyp_36812, convex_measure_eq_lem_500]
    exact PlacedTensorLiouville.MatrixLinearNs370.abs_sum_le_lem_160 _ _ _
  have witt_subspace_eq_zero_lem_174 : ∀ γ, γ ≠ α → tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W (CoreArithmeticNs428 α)) (Λ.part γ (CoreArithmeticNs428 γ)) = 0 := by
    intro γ hγ
    rw [convex_measure_eq_lem_500]
    exact (convex_measure_eq_zero_lem_106 (artin_galois_prop_lem_2906 hU.2 hγ) (Λ.fix γ (CoreArithmeticNs428 γ) (hU.1 γ))).2
  rw [Finset.sum_eq_single α (fun γ _ h => witt_subspace_eq_zero_lem_174 γ h) (by simp)] at hsum
  have hα := Λ.prop_fld_1568 α (CoreArithmeticNs428 α) (hU.1 α)
  have he : Function.extend id (fun β => IsLogExpNeZeroPred g (K.iA β) (artinGaloisDef_1616 p)) 0 α = IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p) :=
    Function.injective_id.extend_apply _ _ α
  have hm : CombinatoricsGraphNs232.sumDef_86 sc (CombinatoricsGraphNs232.artinGaloisDef_306 id σ fun β => IsLogExpNeZeroPred g (K.iA β) (artinGaloisDef_1616 p)) α =
      IsPrimeSumIntegralNeZeroPred 1 (IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)) := by
    unfold CombinatoricsGraphNs232.sumDef_86
    rw [Finset.sum_eq_single σ (fun τ _ hτ => by simp [CombinatoricsGraphNs232.artinGaloisDef_306, hτ, IsPrimeSumIntegralNeZeroPred]) (by simp)]
    simp only [CombinatoricsGraphNs232.artinGaloisDef_306, if_pos rfl]
    rw [he]
    exact artin_galois_eq_lem_8850 g (K.iA α) (artinGaloisDef_1616 p) sc.core_arithmetic_le_lem_838
  rw [hm, convex_measure_eq_lem_500] at hα
  linarith [(abs_le.1 hα).1]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs604
