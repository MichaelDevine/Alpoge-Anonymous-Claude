module

public import Proofs.ConvexMeasure.MatrixLinearNs370FlatSumNe8Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTestConvexMeasureTestPart2
import all Proofs.ConvexMeasure.MatrixLinearNs370FlatSumNe8Part2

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
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : FilteredRingGrading.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)))
include rep

private theorem sum_integral_eq_zero_lem (j : σ) {F : ℝ → ℝ} (hF : ConvexMeasureTestNs F) :
    ∫ ω, X j ω * F (∑ i, X i ω - X j ω) ∂ν = 0 := by
  have deriv_norm_eventually_lem := hE.tensor_liouville_eq_of_matrix_lem (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.convex_measure_eq_lem_2396 (fun i : {i // i ≠ j} => hγ i) deriv_norm_eventually_lem
  exact D.integral_eq_zero_of_integrable_measurable_lem (hγ j) (hE.mvpoly_poly_eq_lem j) deriv_norm_eventually_lem.1 fix fix
    (D.convex_measure_eq_zero_lem_1080 (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix)
    (D.convex_measure_eq_zero_lem_1080 (hγ j) hE (fun i => i.2) fix)
    (rep j) (D.sum_ne_lem_8 rep j) (D.sum_ne_lem_8 rep j) (F := fun z => F z.1)
    (hF.measurable_exp_eq_of_cont_lem_2.comp measurable_fst)
    (hF.integrable_abs_integral_eq_lem (D.convex_measure_eq_lem_2966 (hγ j) (hE.mvpoly_poly_eq_lem j) (rep j)).integrable_supp_eq_lem
      (D.sum_eq_lem_870 hγ hE rep j).measurable_exp_eq_of_cont_lem_2)
private theorem sum_integral_eq_lem (hp : 3 ≤ p) (j : σ) {F : ℝ → ℝ} (hF : ConvexMeasureTestNs F) :
    ∫ ω, X j ω ^ 2 * F (∑ i, X i ω - X j ω) ∂ν =
      norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ j) (E j)) ^ 2 * ∫ ω, F (∑ i, X i ω - X j ω) ∂ν := by
  have V := (D.sum_eq_lem_870 hγ hE rep j).measurable_exp_eq_of_cont_lem_2
  refine FilteredRingGrading.Flat.integral_eq_of_integrable_measurable_lem_8 (rep j) (D.sum_ne_lem_8 rep j) (fun a => ?_) hF.measurable_exp_eq_of_cont_lem_2
    (hF.integrable_abs_integral_eq_lem ((D.convex_measure_eq_lem_2966 (hγ j) (hE.mvpoly_poly_eq_lem j) (rep j)).pow 2).integrable_supp_eq_lem V) (hF.integrable_supp_eq_lem V)
  exact D.convex_measure_eq_lem_5594 (fun i : {i // i ≠ j} => hγ i)
    (hE.tensor_liouville_eq_of_matrix_lem (Equiv.optionSubtypeNe j).injective) a hp (hγ j)
private theorem abs_sum_integral_le_lem_2 (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : ConvexMeasureTestNs2 f f' L) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν -
        (∑ j, norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ j) (E j)) ^ 2) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ t, |t| ^ 3 ∂(D.zmod_eq_of_measurable_lem_2 (γ j) (E j)).schemes_curves_eq_lem_2 +
        norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ j) (E j)) ^ 2 * ∫ t, |t| ∂(D.zmod_eq_of_measurable_lem_2 (γ j) (E j)).schemes_curves_eq_lem_2) := by
  have key := h.log_card_sum_le_lem_2 (fun α => D.convex_measure_eq_lem_2966 (hγ α) (hE.mvpoly_poly_eq_lem α) (rep α)) (fun _ => sq_nonneg _)
    (fun j => sum_integral_eq_zero_lem D hγ hE rep j h.bdd) (fun j => sum_integral_eq_lem D hγ hE rep hp j h.val_fld_4460)
  simpa only [fun j => FilteredRingGrading.Flat.integral_eq_lem_160 (rep j) (F := fun t => |t| ^ 3) (by fun_prop),
    fun j => FilteredRingGrading.Flat.integral_eq_lem_160 (rep j) (F := fun t => |t|) (by fun_prop)] using key
end Flat

private theorem disjoint_exists_lem_14 {N q : ℕ} (hq : q = p ^ (2 * N)) :
    ∃ (E' : (Σ _ : σ, Fin q) → towerBound → ZMod p)
    (_ : MatrixLinearNs1134 fun ω j => E' j ω) (ν : Measure ((Σ _ : σ, Fin q) → ℝ)) (_ : IsFiniteMeasure ν)
    (Φ : FilteredRingGrading.Flat (W.M.Sub Unit) ν), (∀ j, Φ.Rep (fun ω => ω j) (D.zmod_eq_of_measurable_lem_2 (γ j.1) (E' j))) ∧
      ∀ F : ℝ → ℝ, Measurable F →
        ∫ s, F s ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2 = ∫ ω, F (((p : ℝ) ^ N)⁻¹ * ∑ j, ω j) ∂ν := by
  obtain ⟨E', h_exp_le_hyp_114⟩ := zmod_eq_of_prime_lem_20 p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ :=
    D.power_2 (fun _ => q) (fun _ => hq ▸ pow_pos (Fact.out : p.Prime).pos _) hE h_exp_le_hyp_114
  obtain ⟨ν, fin, Φ, rep⟩ := D.convex_measure_exists_lem_52 h_exp_le_hyp_114 id (fun j => γ j.1) fun j => hγ j.1
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = ((p : ℝ) ^ N)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, hq, Nat.cast_pow, pow_mul',
      Real.sqrt_sq (by positivity)]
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
    |∫ s, s * f s ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2 -
        (∑ α, norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2| ≤
      ((p : ℝ) ^ N)⁻¹ * (L * ∑ α, (∫ t, |t| ^ 3 ∂(D.zmod_eq_of_measurable_lem_2 (γ α) (E α)).schemes_curves_eq_lem_2 +
        norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) ^ 2 * ∫ t, |t| ∂(D.zmod_eq_of_measurable_lem_2 (γ α) (E α)).schemes_curves_eq_lem_2)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * N) := ⟨_, rfl⟩
  obtain ⟨E', h_exp_le_hyp_114, ν, _, Φ, rep, law⟩ := disjoint_exists_lem_14 D hγ hE hq
  set u : ℝ := ((p : ℝ) ^ N)⁻¹ with hu
  have hu0 : 0 ≤ u := by positivity
  have cont_eq_zero_lem : u ^ 2 * q = 1 := by
    rw [hu, hq, inv_pow, ← pow_mul, Nat.cast_pow, mul_comm N 2]
    exact inv_mul_cancel₀ (by positivity)
  have witt_subspace_eq_of_mvpoly_poly_lem_350 : ∀ j : Σ _ : σ, Fin q, (D.zmod_eq_of_measurable_lem_2 (γ j.1) (E' j)).schemes_curves_eq_lem_2 = (D.zmod_eq_of_measurable_lem_2 (γ j.1) (E j.1)).schemes_curves_eq_lem_2 :=
    fun j => D.convex_measure_eq_of_zmod_lem_212 hγ j.1 (h_exp_le_hyp_114.mvpoly_poly_eq_lem j) (hE.mvpoly_poly_eq_lem j.1)
  have hc : ∀ j : Σ _ : σ, Fin q,
      norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ j.1) (E' j)) ^ 2 = norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ j.1) (E j.1)) ^ 2 := fun j => by
    rw [FilteredRingGrading.integral_eq_lem_364, FilteredRingGrading.integral_eq_lem_364, witt_subspace_eq_of_mvpoly_poly_lem_350]
  have main := abs_sum_integral_le_lem_2 D (fun j => hγ j.1) h_exp_le_hyp_114 rep hp (h.tensorLiouvilleDef_6 u)
  beta_reduce at main
  simp only [hc, witt_subspace_eq_of_mvpoly_poly_lem_350, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, integral_const_mul] at main
  rw [law (fun s => s * f s) (measurable_id.mul h.bdd.measurable_exp_eq_of_cont_lem_2), law _ h.val_fld_4460.measurable_exp_eq_of_cont_lem_2]
  simp only [mul_assoc, integral_const_mul, ← Finset.mul_sum, Fintype.sum_sigma] at main ⊢
  have fin : ∀ A B C R : ℝ, |A - q * (C * (u * B))| ≤ u ^ 2 * (L * (q * R)) →
      |u * A - C * B| ≤ u * (L * R) := fun A B C R hm => by
    have key : u * A - C * B = u * (A - q * (C * (u * B))) := by linear_combination (C * B) * cont_eq_zero_lem
    rw [key, abs_mul, abs_of_nonneg hu0]
    exact (mul_le_mul_of_nonneg_left hm hu0).trans_eq (by linear_combination u * L * R * cont_eq_zero_lem)
  exact fin _ _ _ _ main
theorem sum_integral_eq_lem_8 (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : ConvexMeasureTestNs2 f f' L) :
    ∫ s, s * f s ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2 =
      (∑ α, norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2 := by
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' (x := atTop) ?_ fun N =>
    abs_sum_integral_le_lem D hγ hE hp h N))
  have one : (1 : ℝ) < p := Nat.one_lt_cast.2 (by omega)
  convert (tendsto_pow_atTop_atTop_of_one_lt one).inv_tendsto_atTop.mul_const _ using 2
  simp
end PlacedTensorLiouville.MatrixLinearNs1650
