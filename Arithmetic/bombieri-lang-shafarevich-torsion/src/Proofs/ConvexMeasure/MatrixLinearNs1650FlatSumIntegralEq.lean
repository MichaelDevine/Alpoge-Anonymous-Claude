module

public import Proofs.ConvexMeasure.MatrixLinearNs370FlatSumNe8
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTestConvexMeasureTest
import all Proofs.ConvexMeasure.MatrixLinearNs370FlatSumNe8

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] (D : ConvexMeasureNs90 W)
  {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, ConvexMeasureNs1140 p (γ α))
  {E : σ → towerBound → ZMod p} (hE : MatrixLinearNs1134 fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : FilteredRingGrading.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)))
include rep

private theorem sum_integral_eq_zero_lem (j : σ) {F : ℝ → ℝ} (hF : ConvexMeasureTestNs F) : ∫ ω, X j ω * F (∑ i, X i ω - X j ω) ∂ν = 0 := by
  have deriv_norm_eventually_lem := hE.tensor_liouville_eq_of_matrix_lem (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.convex_measure_eq_lem_2396 (fun i : {i // i ≠ j} => hγ i) deriv_norm_eventually_lem
  have matrix_linear_eq_zero_lem_1342 := D.convex_measure_eq_zero_lem_1080 (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix
  exact D.integral_eq_zero_of_integrable_measurable_lem (hγ j) (hE.mvpoly_poly_eq_lem j) deriv_norm_eventually_lem.1 fix fix matrix_linear_eq_zero_lem_1342 matrix_linear_eq_zero_lem_1342 (rep j) (D.sum_ne_lem_8 rep j)
    (D.sum_ne_lem_8 rep j) (hF.measurable_exp_eq_of_cont_lem_2.comp measurable_fst)
    (hF.integrable_abs_integral_eq_lem (D.convex_measure_eq_lem_2966 (hγ j) (hE.mvpoly_poly_eq_lem j) (rep j)).integrable_supp_eq_lem (D.sum_eq_lem_870 hγ hE rep j).measurable_exp_eq_of_cont_lem_2)

private theorem sum_integral_eq_lem (hp : 3 ≤ p) (j : σ) {F : ℝ → ℝ} (hF : ConvexMeasureTestNs F) :
    ∫ ω, X j ω ^ 2 * F (∑ i, X i ω - X j ω) ∂ν =
      norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ j) (E j)) ^ 2 * ∫ ω, F (∑ i, X i ω - X j ω) ∂ν := by
  have others := (D.sum_eq_lem_870 hγ hE rep j).measurable_exp_eq_of_cont_lem_2
  exact FilteredRingGrading.Flat.integral_eq_of_integrable_measurable_lem_8 (rep j) (D.sum_ne_lem_8 rep j) (fun a => D.convex_measure_eq_lem_5594 (fun i : {i // i ≠ j} => hγ i)
    (hE.tensor_liouville_eq_of_matrix_lem (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) hF.measurable_exp_eq_of_cont_lem_2
    (hF.integrable_abs_integral_eq_lem ((D.convex_measure_eq_lem_2966 (hγ j) (hE.mvpoly_poly_eq_lem j) (rep j)).pow 2).integrable_supp_eq_lem others) (hF.integrable_supp_eq_lem others)

private theorem abs_sum_integral_le_lem_2 (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : ConvexMeasureTestNs2 f f' L) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν - (∑ j, norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ j) (E j)) ^ 2) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ t, |t| ^ 3 ∂(D.zmod_eq_of_measurable_lem_2 (γ j) (E j)).schemes_curves_eq_lem_2 +
        norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ j) (E j)) ^ 2 * ∫ t, |t| ∂(D.zmod_eq_of_measurable_lem_2 (γ j) (E j)).schemes_curves_eq_lem_2) := by
  simp only [fun j => FilteredRingGrading.Flat.integral_eq_lem_160 (rep j) (F := fun t => |t| ^ 3) (by fun_prop),
    fun j => FilteredRingGrading.Flat.integral_eq_lem_160 (rep j) (F := fun t => |t|) (by fun_prop)]
  exact h.log_card_sum_le_lem_2 (fun α => D.convex_measure_eq_lem_2966 (hγ α) (hE.mvpoly_poly_eq_lem α) (rep α)) (fun _ => sq_nonneg _)
    (fun j => sum_integral_eq_zero_lem D hγ hE rep j h.bdd) fun j => sum_integral_eq_lem D hγ hE rep hp j h.val_fld_4460
end Flat

private theorem disjoint_exists_lem_14 {N q : ℕ} (hq : q = p ^ (2 * N)) : ∃ (E' : (Σ _ : σ, Fin q) → towerBound → ZMod p)
    (_ : MatrixLinearNs1134 fun ω j => E' j ω) (ν : Measure ((Σ _ : σ, Fin q) → ℝ)) (_ : IsFiniteMeasure ν)
    (Φ : FilteredRingGrading.Flat (W.M.Sub Unit) ν), (∀ j, Φ.Rep (fun ω => ω j) (D.zmod_eq_of_measurable_lem_2 (γ j.1) (E' j))) ∧
      ∀ F : ℝ → ℝ, Measurable F → ∫ s, F s ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2 = ∫ ω, F (((p : ℝ) ^ N)⁻¹ * ∑ j, ω j) ∂ν := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = ((p : ℝ) ^ N)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (by positivity)]
  obtain ⟨E', h_exp_le_hyp_114⟩ := zmod_eq_of_prime_lem_20 p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.power_2 (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE h_exp_le_hyp_114
  obtain ⟨ν, fin, Φ, rep⟩ := D.convex_measure_exists_lem_52 h_exp_le_hyp_114 id (fun j => γ j.1) fun j => hγ j.1
  have left : ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (core_arithmetic_prop_lem_1546 Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.zmodDef_96 γ E := by
    rw [convex_measure_eq_lem_2378]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, ((p : ℝ) ^ N)⁻¹ * ∑ l, ω ⟨α, l⟩)
      (ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ hψ (core_arithmetic_prop_lem_1546 Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [convex_measure_eq_lem_2378]
    refine sum_mem_of_measurable_lem_6 _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.convex_measure_eq_lem_7508 (hγ α) (h_exp_le_hyp_114.mvpoly_poly_eq_lem _) hq, ← root]
    exact Φ.smul _ (sum_mem_of_measurable_lem_6 _ fun l => rep ⟨α, l⟩)
  refine ⟨E', h_exp_le_hyp_114, ν, fin, Φ, rep, fun F hF => ?_⟩
  rw [← left, convex_measure_eq_lem_1608, ← convex_measure_eq_lem_1608 ψ hψ, FilteredRingGrading.Flat.integral_eq_lem_160 right hF]
  simp only [← Finset.mul_sum, Fintype.sum_sigma]

private theorem abs_sum_integral_le_lem (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : ConvexMeasureTestNs2 f f' L) (N : ℕ) :
    |∫ s, s * f s ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2 - (∑ α, norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2| ≤
      ((p : ℝ) ^ N)⁻¹ * (L * ∑ α, (∫ t, |t| ^ 3 ∂(D.zmod_eq_of_measurable_lem_2 (γ α) (E α)).schemes_curves_eq_lem_2 +
        norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) ^ 2 * ∫ t, |t| ∂(D.zmod_eq_of_measurable_lem_2 (γ α) (E α)).schemes_curves_eq_lem_2)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * N) := ⟨_, rfl⟩
  obtain ⟨E', h_exp_le_hyp_114, ν, _, Φ, rep, law⟩ := disjoint_exists_lem_14 D hγ hE hq
  obtain ⟨u, hu⟩ : ∃ u, u = ((p : ℝ) ^ N)⁻¹ := ⟨_, rfl⟩
  have submodule_abs_mem_lem_42 : 0 < u := by rw [hu]; positivity
  have cont_eq_zero_lem : u ^ 2 * q = 1 := by
    rw [hu, hq, inv_pow, ← pow_mul, Nat.cast_pow, mul_comm N 2]
    exact inv_mul_cancel₀ (by positivity)
  have witt_subspace_eq_of_mvpoly_poly_lem_350 : ∀ j : Σ _ : σ, Fin q, (D.zmod_eq_of_measurable_lem_2 (γ j.1) (E' j)).schemes_curves_eq_lem_2 = (D.zmod_eq_of_measurable_lem_2 (γ j.1) (E j.1)).schemes_curves_eq_lem_2 := fun j =>
    D.convex_measure_eq_of_zmod_lem_212 hγ j.1 (h_exp_le_hyp_114.mvpoly_poly_eq_lem j) (hE.mvpoly_poly_eq_lem j.1)
  have card_eq_lem_300 : ∀ g : σ → ℝ, ∑ j : Σ _ : σ, Fin q, g j.1 = q * ∑ α, g α := fun g => by
    simp [Fintype.sum_sigma, Finset.mul_sum]
  have main := abs_sum_integral_le_lem_2 D (fun j => hγ j.1) h_exp_le_hyp_114 rep hp (h.tensorLiouvilleDef_6 u)
  simp only [FilteredRingGrading.integral_eq_lem_364, witt_subspace_eq_of_mvpoly_poly_lem_350] at main
  rw [card_eq_lem_300 fun α => ∫ a, a ^ 2 ∂(D.zmod_eq_of_measurable_lem_2 (γ α) (E α)).schemes_curves_eq_lem_2, card_eq_lem_300 fun α => ∫ t, |t| ^ 3 ∂(D.zmod_eq_of_measurable_lem_2 (γ α) (E α)).schemes_curves_eq_lem_2 +
    (∫ a, a ^ 2 ∂(D.zmod_eq_of_measurable_lem_2 (γ α) (E α)).schemes_curves_eq_lem_2) * ∫ t, |t| ∂(D.zmod_eq_of_measurable_lem_2 (γ α) (E α)).schemes_curves_eq_lem_2, integral_const_mul] at main
  rw [law (fun s => s * f s) (measurable_id'.mul h.bdd.measurable_exp_eq_of_cont_lem_2), law _ h.val_fld_4460.measurable_exp_eq_of_cont_lem_2, ← hu]
  simp only [FilteredRingGrading.integral_eq_lem_364, mul_assoc u, integral_const_mul]
  have matrixDef_808 := mul_le_mul_of_nonneg_left main submodule_abs_mem_lem_42.le
  rw [← abs_of_pos submodule_abs_mem_lem_42, ← abs_mul, abs_of_pos submodule_abs_mem_lem_42] at matrixDef_808
  convert matrixDef_808 using 1
  · congr 1
    linear_combination ((∑ α, ∫ a, a ^ 2 ∂(D.zmod_eq_of_measurable_lem_2 (γ α) (E α)).schemes_curves_eq_lem_2) * ∫ ω, f' (u * ∑ j, ω j) ∂ν) * cont_eq_zero_lem
  · linear_combination -(u * L * ∑ α, (∫ t, |t| ^ 3 ∂(D.zmod_eq_of_measurable_lem_2 (γ α) (E α)).schemes_curves_eq_lem_2 +
      (∫ a, a ^ 2 ∂(D.zmod_eq_of_measurable_lem_2 (γ α) (E α)).schemes_curves_eq_lem_2) * ∫ t, |t| ∂(D.zmod_eq_of_measurable_lem_2 (γ α) (E α)).schemes_curves_eq_lem_2)) * cont_eq_zero_lem

theorem sum_integral_eq_lem_8 (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : ConvexMeasureTestNs2 f f' L) :
    ∫ s, s * f s ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2 = (∑ α, norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2 := by
  have small : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have le := ge_of_tendsto' (small.mul_const _) (abs_sum_integral_le_lem D hγ hE hp h)
  rwa [zero_mul, abs_nonpos_iff, sub_eq_zero] at le

end PlacedTensorLiouville.MatrixLinearNs1650
