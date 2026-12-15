module

public import Proofs.WittSubspace.Frames2WittSubspaceEqPart4
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs3666
public import Proofs.ConvexMeasure.HeightsCoreArithmeticNs226
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart85

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

namespace CoreArithmeticNs1820

variable {p : ℕ} [Fact p.Prime]

theorem matrix_eq_lem_2976 (σ : Type) [Fintype σ] [DecidableEq σ] : IsFrame (1 : Matrix σ σ (WittSubspaceNs46 p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (WittSubspaceNs46 p)) α l).coeff 0) = fun α => Pi.single α (1 : MatrixLinearNs370.AlgClosureLoc6 p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold IsFrame
  rw [key]
  convert (Pi.basisFun (MatrixLinearNs370.AlgClosureLoc6 p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]

theorem core_arithmetic_le_lem_4018 {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (c + d + 1))
  have hpos : 0 < ε := lt_min one_pos (div_pos he (by linarith))
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ e / (c + d + 1) := min_le_right _ _
  have h3 : ε * (c + d + 1) ≤ e := (le_div_iff₀ (by linarith)).1 h2
  have h4 : d * ε * ε ≤ d * ε := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd hpos.le)
    linarith
  have := h ε hpos h1
  nlinarith

theorem abs_le_lem_536 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x y x' y' : X) {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x' y'| ≤ norm_integral_eq_of_measurable_lem x * ε + (norm_integral_eq_of_measurable_lem y + ε) * ε := by
  have first : |tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x y'| ≤ norm_integral_eq_of_measurable_lem x * ε :=
    (abs_le_lem_896 x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (convex_measure_eq_zero_lem_728 x))
  have hny : norm_integral_eq_of_measurable_lem y' ≤ norm_integral_eq_of_measurable_lem y + ε := by
    have := dist_triangle y' y 0
    simp only [CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem] at *
    linarith
  have second : |tensorLiouvilleDef_126 x y' - tensorLiouvilleDef_126 x' y'| ≤ (norm_integral_eq_of_measurable_lem y + ε) * ε := by
    rw [convex_measure_eq_lem_500 x y', convex_measure_eq_lem_500 x' y']
    exact (abs_le_lem_896 y' x x').trans
      (mul_le_mul hny (by rwa [dist_comm]) dist_nonneg ((convex_measure_eq_zero_lem_728 y').trans hny))
  calc |tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x' y'| = |(tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x y') + (tensorLiouvilleDef_126 x y' - tensorLiouvilleDef_126 x' y')| := by ring_nf
    _ ≤ |tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x y'| + |tensorLiouvilleDef_126 x y' - tensorLiouvilleDef_126 x' y'| := abs_add_le _ _
    _ ≤ norm_integral_eq_of_measurable_lem x * ε + (norm_integral_eq_of_measurable_lem y + ε) * ε := add_le_add first second

end CoreArithmeticNs1820

open CoreArithmeticNs1820 in
theorem core_arithmetic_eq_lem_4244 : CoreArithmeticNs1820 := by
  intro h_ne_zero_hyp_354 p _ _ W n ζ ξ κ _ _ hex h_eq_hyp_6812 matrix_linear_mem_lem_1702 A σ _ _ _ _ Z w a b IsConvexMeasureExistsPred82 hw
  obtain ⟨κ₁, l, h_ne_zero_hyp_48⟩ := hex.zeta
  obtain ⟨E, hE, h_step_hyp_47996⟩ := matrix_linear_mem_lem_1702 (I := Bool) (τ := fun _ => σ) Z w (fun _ => (1 : Matrix σ σ (WittSubspaceNs46 p)))
    (fun i => if i then a else b) IsConvexMeasureExistsPred82 hw fun _ => matrix_eq_lem_2976 σ
  have hG := h_ne_zero_hyp_48.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * Heights.matrixMatrixDef_4 σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |tensorLiouvilleDef_126 (ξ Z w a) (ξ Z w b) - G| ≤
      (norm_integral_eq_of_measurable_lem (ξ Z w a) + norm_integral_eq_of_measurable_lem (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := h_step_hyp_47996 ε hε
    have h_step_hyp_35032 : ∀ c : σ × Fin n → ℝ≥0, MatrixLinearExpansionNs (artin_galois_eq_lem_1890 hΦ (ξ E 1 c)) (ξ Z w c) ε →
        dist (artin_galois_eq_lem_1890 hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [h_eq_hyp_6812.base E c hE] at h
      exact (h_ne_zero_hyp_354 p W.M fun _ => artin_galois_eq_lem_1890 hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have artin_galois_eq_lem_276 := h_step_hyp_35032 a (by simpa using hN true)
    have cont_sum_eq_lem_2 := h_step_hyp_35032 b (by simpa using hN false)
    have hip : tensorLiouvilleDef_126 (artin_galois_eq_lem_1890 hΦ (ζ E a)) (artin_galois_eq_lem_1890 hΦ (ζ E b)) = G := by
      rw [ConvexMeasureNs826.convex_measure_eq_lem_7356]; exact hG
    have := abs_le_lem_536 (ξ Z w a) (ξ Z w b) _ _ artin_galois_eq_lem_276 cont_sum_eq_lem_2
    rw [hip] at this
    nlinarith
  have h0 := core_arithmetic_le_lem_4018 (add_nonneg (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
