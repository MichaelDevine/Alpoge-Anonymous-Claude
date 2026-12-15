module

public import Proofs.WittSubspace.Frames2WittSubspaceEqPart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart57
public import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearIffPart2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs3666
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart85

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

namespace ConvexMeasureNs1516

private theorem tendsto_integral_eq_of_integrable_lem (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    Tendsto (fun k : ℕ => μ.real (Ici (a - 1 / ((k : ℝ) + 1)))) atTop (𝓝 (μ.real (Ici a))) := by
  have anti : Antitone fun k : ℕ => Ici (a - 1 / ((k : ℝ) + 1)) := by
    intro k k' hk
    refine Ici_subset_Ici.2 (sub_le_sub_left ?_ a)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have inter : (⋂ k : ℕ, Ici (a - 1 / ((k : ℝ) + 1))) = Ici a := by
    ext t
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun h => le_of_not_gt fun lt => ?_, fun h k => (sub_le_self a (by positivity)).trans h⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
    linarith [h k]
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun _ => measurableSet_Ici.nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  rw [inter] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim

private theorem convex_measure_eq_lem_1916 {L : Type} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} {G : Measure ℝ} [IsFiniteMeasure G]
    (h : ∀ δ > 0, ∃ x : FilteredRingGrading L, x.schemes_curves_eq_lem_2 = G ∧ MatrixLinearExpansionNs x y δ) : y.schemes_curves_eq_lem_2 = G := by
  have pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  refine FilteredRingGrading.convex_measure_eq_lem_4284 y fun a => le_antisymm ?_ ?_
  · rw [← FilteredRingGrading.convex_measure_eq_lem_1800]
    refine ge_of_tendsto' (tendsto_integral_eq_of_integrable_lem y.schemes_curves_eq_lem_2 a) fun k => ?_
    obtain ⟨x, hx, sum_ne_zero_of_abs_lem⟩ := h _ (pos k)
    rw [← hx, FilteredRingGrading.convex_measure_eq_lem_1800, FilteredRingGrading.convex_measure_eq_lem_1800]
    exact FilteredRingGrading.convex_measure_le_lem_2072 (sum_ne_zero_of_abs_lem.1 a)
  · refine ge_of_tendsto' (tendsto_integral_eq_of_integrable_lem G a) fun k => ?_
    obtain ⟨x, hx, sum_ne_zero_of_abs_lem⟩ := h _ (pos k)
    rw [← hx, FilteredRingGrading.convex_measure_eq_lem_1800]
    exact FilteredRingGrading.convex_measure_le_lem_2072 (sum_ne_zero_of_abs_lem.2 a)

private theorem convex_measure_eq_lem_6400 {L : Type} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} {s : ℝ}
    (h : ∀ δ > 0, ∃ x : FilteredRingGrading L, norm_integral_eq_of_measurable_lem x = s ∧ MatrixLinearExpansionNs x y δ) : norm_integral_eq_of_measurable_lem y = s := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have root : (0 : ℝ) < √(mass_2 L) + 1 := by positivity
  obtain ⟨x, hx, sum_ne_zero_of_abs_lem⟩ := h (ε / (√(mass_2 L) + 1)) (div_pos hε root)
  have close : dist x y ≤ ε / (√(mass_2 L) + 1) * √(mass_2 L) :=
    FilteredRingGrading.convex_measure_le_lem_1622 (div_pos hε root).le (fun a => sum_ne_zero_of_abs_lem.1 a) fun a => sum_ne_zero_of_abs_lem.2 a
  have small : ε / (√(mass_2 L) + 1) * √(mass_2 L) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ root]
    nlinarith [Real.sqrt_nonneg (mass_2 L)]
  rw [Real.dist_eq, ← hx, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem]
  exact (abs_dist_sub_le y x 0).trans ((dist_comm y x ▸ close).trans small)

private theorem matrix_eq_lem_2976 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    IsFrame (1 : Matrix σ σ (WittSubspaceNs46 p)) := by
  have polynomial_rings_eq_lem_4394 : (fun α l => ((1 : Matrix σ σ (WittSubspaceNs46 p)) α l).coeff 0) = fun α => Pi.basisFun (MatrixLinearNs370.AlgClosureLoc6 p) σ α := by
    ext α l
    by_cases e : α = l <;> simp [Matrix.one_apply, e, eq_comm]
  unfold IsFrame
  rw [polynomial_rings_eq_lem_4394]
  exact (Pi.basisFun (MatrixLinearNs370.AlgClosureLoc6 p) σ).linearIndependent

end ConvexMeasureNs1516

open ConvexMeasureNs1516 in
theorem convex_measure_eq_lem_5998 : ConvexMeasureNs1516 := by
  intro _ p _ _ W n ζ ξ κ _ _ hex h_eq_hyp_6812 matrix_linear_mem_lem_1702 A σ _ _ _ Z w a IsConvexMeasureExistsPred82 hw
  classical
  obtain ⟨E, hE, h_step_hyp_47996⟩ := matrix_linear_mem_lem_1702 (I := Unit) (τ := fun _ => σ) Z w (fun _ => 1) (fun _ => a) IsConvexMeasureExistsPred82 hw
    fun _ => matrix_eq_lem_2976
  have base := h_eq_hyp_6812.base E a hE
  have sum_ne_zero_of_abs_lem : ∀ δ > 0, ∃ x : W.M.F, (x.schemes_curves_eq_lem_2 = (ζ E a).schemes_curves_eq_lem_2 ∧ norm_integral_eq_of_measurable_lem x = norm_integral_eq_of_measurable_lem (ζ E a)) ∧ MatrixLinearExpansionNs x (ξ Z w a) δ := by
    intro δ hδ
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, h⟩ := h_step_hyp_47996 δ hδ
    refine ⟨artin_galois_eq_lem_1890 hΦ (ζ E a), ⟨ConvexMeasureNs826.convex_measure_eq_lem_1608 _ _ _, MatrixLinearNs1650.matrix_linear_iff_lem_204 _ _ _⟩, ?_⟩
    simpa only [base, Matrix.one_mul] using h ()
  have hn := hex.normal E a hE
  unfold MatrixLinearNs1650.PolynomialRingsNs74 at hn ⊢
  rw [convex_measure_eq_lem_1916 fun δ hδ => (sum_ne_zero_of_abs_lem δ hδ).imp fun _ h => ⟨h.1.1, h.2⟩,
    convex_measure_eq_lem_6400 fun δ hδ => (sum_ne_zero_of_abs_lem δ hδ).imp fun _ h => ⟨h.1.2, h.2⟩]
  exact hn
