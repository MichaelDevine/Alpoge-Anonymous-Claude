module

public import Proofs.ConvexMeasure.MatrixLinearNs370Zmod192

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] (D : ConvexMeasureNs90 W)
namespace ConvexMeasureNs90
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, ConvexMeasureNs1140 p (γ α))
  {E : σ → towerBound → ZMod p} (hE : MatrixLinearNs1134 fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : FilteredRingGrading.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)))
include rep

omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
private theorem sum_ne_lem_8 (j : σ) :
    Φ.Rep (fun ω => ∑ i, X i ω - X j ω) (D.zmodDef_96 (fun i : {i // i ≠ j} => γ i) fun i => E i) := by
  have e : ∀ ω, ∑ i, X i ω - X j ω = ∑ i : {i // i ≠ j}, X i ω := fun ω => by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, add_sub_cancel_left]
  simpa only [e, zmodDef_96] using sum_mem_of_measurable_lem_6 (Φ := Φ) Finset.univ fun i : {i // i ≠ j} => rep i

private theorem sum_eq_lem_870 (j : σ) : ConvexMeasureNs2174 ν fun ω => ∑ i, X i ω - X j ω :=
  have core_arithmetic_iff_lem_726 := fun α => D.convex_measure_eq_lem_2966 (hγ α) (hE.mvpoly_poly_eq_lem α) (rep α)
  (ConvexMeasureNs2174.core_arithmetic_prop_lem_8 _ fun α _ => core_arithmetic_iff_lem_726 α).core_arithmetic_prop_lem_12 (core_arithmetic_iff_lem_726 j)

private theorem convexMeasureDef_242 (j : σ) (n : ℕ) : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
  have deriv_norm_eventually_lem := hE.tensor_liouville_eq_of_matrix_lem (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.convex_measure_eq_lem_2396 (fun i : {i // i ≠ j} => hγ i) deriv_norm_eventually_lem
  have matrix_linear_eq_zero_lem_1342 := D.convex_measure_eq_zero_lem_1080 (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix
  exact D.integral_eq_zero_of_integrable_measurable_lem (hγ j) (hE.mvpoly_poly_eq_lem j) deriv_norm_eventually_lem.1 fix fix matrix_linear_eq_zero_lem_1342 matrix_linear_eq_zero_lem_1342 (rep j) (D.sum_ne_lem_8 rep j)
    (D.sum_ne_lem_8 rep j) (F := fun q => q.1 ^ n) (by fun_prop)
    ((D.convex_measure_eq_lem_2966 (hγ j) (hE.mvpoly_poly_eq_lem j) (rep j)).mul ((D.sum_eq_lem_870 hγ hE rep j).pow n)).integrable_supp_eq_lem

private theorem sum_le_of_convex_lem (hp : 3 ≤ p) (j : σ) (n : ℕ) : ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ n ∂ν =
    norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ j) (E j)) ^ 2 * ∫ ω, (∑ i, X i ω - X j ω) ^ n ∂ν := by
  have others := (D.sum_eq_lem_870 hγ hE rep j).pow n
  exact FilteredRingGrading.Flat.integral_eq_of_integrable_measurable_lem_8 (rep j) (D.sum_ne_lem_8 rep j) (fun a => D.convex_measure_eq_lem_5594 (fun i : {i // i ≠ j} => hγ i)
    (hE.tensor_liouville_eq_of_matrix_lem (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) (F := fun t => t ^ n) (by fun_prop)
    (((D.convex_measure_eq_lem_2966 (hγ j) (hE.mvpoly_poly_eq_lem j) (rep j)).pow 2).mul others).integrable_supp_eq_lem others.integrable_supp_eq_lem

private theorem sum_integral_le_lem_2 (hp : 3 ≤ p) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ j) (E j)) ^ 2) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ t, t ^ (2 * m + 2) ∂(D.zmod_eq_of_measurable_lem_2 (γ j) (E j)).schemes_curves_eq_lem_2) := by
  simp only [fun j => FilteredRingGrading.Flat.integral_eq_lem_160 (rep j) (F := fun t => t ^ (2 * m + 2)) (by fun_prop)]
  exact sum_integral_le_lem_8 (fun α => D.convex_measure_eq_lem_2966 (hγ α) (hE.mvpoly_poly_eq_lem α) (rep α)) (fun _ => sq_nonneg _) hδ m
    (D.convexMeasureDef_242 hγ hE rep) fun j => D.sum_le_of_convex_lem hγ hE rep hp j _
end Flat

theorem integrable_eq_lem_196 (n : ℕ) : Integrable (fun t : ℝ => t ^ n) (D.zmodDef_96 γ E).schemes_curves_eq_lem_2 := by
  obtain ⟨ν, _, Φ, rep⟩ := D.convex_measure_exists_lem_52 hE id γ hγ
  exact (FilteredRingGrading.Flat.integrable_eq_lem_170 (sum_mem_of_measurable_lem_6 _ rep) (by fun_prop)).2
    ((ConvexMeasureNs2174.core_arithmetic_prop_lem_8 _ fun α _ => D.convex_measure_eq_lem_2966 (hγ α) (hE.mvpoly_poly_eq_lem α) (rep α)).pow n).integrable_supp_eq_lem

theorem sum_le_lem_1470 : ∑ α, norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) ^ 2 ≤ norm_integral_eq_of_measurable_lem (D.zmodDef_96 γ E) ^ 2 := by
  rw [← convex_measure_eq_zero_lem_266 (D.zmodDef_96 γ E)]
  refine (Finset.sum_le_sum fun α _ => ?_).trans (abs_sum_le_lem_160 _ _ _)
  rw [convex_measure_eq_lem_500, ← convex_measure_eq_zero_lem_266]
  refine le_trans ?_ (abs_sum_le_lem_160 _ _ _)
  exact Finset.single_le_sum (f := fun β => tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) (D.zmod_eq_of_measurable_lem_2 (γ β) (E β))) (fun β _ =>
    convex_measure_le_lem_1746 (D.convex_measure_eq_lem_1910 (hγ α)) (D.le (hγ α) (hγ α) fun _ _ => le_rfl) (hE.mvpoly_poly_eq_lem α) ((D.convex_measure_eq_lem_6630 (hγ β) hE β).convex_measure_eq_lem_7594 hE.1))
    (Finset.mem_univ α)

omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
private theorem convex_measure_eq_of_zmod_lem_212 (α : σ) {e e' : towerBound → ZMod p} (he : MatrixLinearNs1134 e) (matrix_linear_eq_zero_lem_1192 : MatrixLinearNs1134 e') :
    (D.zmod_eq_of_measurable_lem_2 (γ α) e).schemes_curves_eq_lem_2 = (D.zmod_eq_of_measurable_lem_2 (γ α) e').schemes_curves_eq_lem_2 := by
  obtain ⟨g, rfl⟩ := conj' he.1 matrix_linear_eq_zero_lem_1192.1 fun c => (he.2 c).trans (matrix_linear_eq_zero_lem_1192.2 c).symm
  rw [← D.eqv _ (hγ α) g e he, (convex_measure_eq_lem_924 g _).1]

theorem sum_integral_le_lem_4 (hp : 3 ≤ p) (m N : ℕ) {t : ℝ} (ht : t = ((p : ℝ) ^ N)⁻¹) :
    ∫ s, s ^ (2 * m + 2) ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2 ≤ (2 * m + 1) * ((1 + t) ^ (2 * m) *
      ((∑ α, norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) ^ 2) * ∫ s, s ^ (2 * m) ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2) +
        (t ^ 2 + t) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.zmod_eq_of_measurable_lem_2 (γ α) (E α)).schemes_curves_eq_lem_2) := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have tpos : 0 < t := by rw [ht]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * (2 * N)) := ⟨_, rfl⟩
  have artin_galois_eq_lem_1714 : (t ^ 2) ^ 2 * q = 1 := by
    rw [ht, hq, ← pow_mul, inv_pow, ← pow_mul, Nat.cast_pow, show N * (2 * 2) = 2 * (2 * N) by ring]
    exact inv_mul_cancel₀ (by positivity)
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = t ^ 2 := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, eq_inv_of_mul_eq_one_right artin_galois_eq_lem_1714, Real.sqrt_inv,
      Real.sqrt_sq (sq_nonneg t), inv_inv]
  obtain ⟨E', h_exp_le_hyp_114⟩ := zmod_eq_of_prime_lem_20 p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.power_2 (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE h_exp_le_hyp_114
  obtain ⟨ν, _, Φ, rep⟩ := D.convex_measure_exists_lem_52 h_exp_le_hyp_114 id (fun j => γ j.1) fun j => hγ j.1
  have left : ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (core_arithmetic_prop_lem_1546 Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.zmodDef_96 γ E := by
    rw [convex_measure_eq_lem_2378]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, t ^ 2 * ∑ l, ω ⟨α, l⟩)
      (ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ hψ (core_arithmetic_prop_lem_1546 Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [convex_measure_eq_lem_2378]
    refine sum_mem_of_measurable_lem_6 _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.convex_measure_eq_lem_7508 (hγ α) (h_exp_le_hyp_114.mvpoly_poly_eq_lem _) hq, ← root]
    exact Φ.smul _ (sum_mem_of_measurable_lem_6 _ fun l => rep ⟨α, l⟩)
  have moment : ∀ n : ℕ, ∫ s, s ^ n ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2 = (t ^ 2) ^ n * ∫ ω, (∑ j, ω j) ^ n ∂ν := fun n => by
    rw [← left, convex_measure_eq_lem_1608, ← convex_measure_eq_lem_1608 ψ hψ, FilteredRingGrading.Flat.integral_eq_lem_160 right (by fun_prop), ← integral_const_mul]
    simp only [← Finset.mul_sum, mul_pow, Fintype.sum_sigma]
  have witt_subspace_eq_of_mvpoly_poly_lem_350 : ∀ j : Σ _ : σ, Fin q, (D.zmod_eq_of_measurable_lem_2 (γ j.1) (E' j)).schemes_curves_eq_lem_2 = (D.zmod_eq_of_measurable_lem_2 (γ j.1) (E j.1)).schemes_curves_eq_lem_2 := fun j =>
    D.convex_measure_eq_of_zmod_lem_212 hγ j.1 (h_exp_le_hyp_114.mvpoly_poly_eq_lem j) (hE.mvpoly_poly_eq_lem j.1)
  have main := D.sum_integral_le_lem_2 (fun j => hγ j.1) h_exp_le_hyp_114 rep hp tpos m
  simp only [FilteredRingGrading.integral_eq_lem_364, witt_subspace_eq_of_mvpoly_poly_lem_350, Fintype.sum_sigma (fun j : Σ _ : σ, Fin q => ∫ s, _ ∂(D.zmod_eq_of_measurable_lem_2 (γ j.1) (E j.1)).schemes_curves_eq_lem_2),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at main
  rw [moment, moment]
  refine (mul_le_mul_of_nonneg_left main (by positivity)).trans_eq ?_
  have split : t ^ 2 + t = t ^ 2 * (1 + t⁻¹) := by field_simp
  simp only [FilteredRingGrading.integral_eq_lem_364, split, mul_pow (t ^ 2), pow_add (t ^ 2)]
  linear_combination (2 * m + 1) * (t ^ 2) ^ (2 * m) * ((1 + t) ^ (2 * m) *
    ((∑ α, ∫ s, s ^ 2 ∂(D.zmod_eq_of_measurable_lem_2 (γ α) (E α)).schemes_curves_eq_lem_2) * ∫ ω, (∑ j, ω j) ^ (2 * m) ∂ν) +
      (1 + t⁻¹) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.zmod_eq_of_measurable_lem_2 (γ α) (E α)).schemes_curves_eq_lem_2) * artin_galois_eq_lem_1714

theorem integral_le_lem_90 (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2 ≤
    (2 * m + 1) * (norm_integral_eq_of_measurable_lem (D.zmodDef_96 γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2) := by
  set c := ∑ α, norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) ^ 2
  set M := ∫ s, s ^ (2 * m) ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2
  set R := ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.zmod_eq_of_measurable_lem_2 (γ α) (E α)).schemes_curves_eq_lem_2
  have small : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have cont : Continuous fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * (c * M) + (t ^ 2 + t) ^ (2 * m) * R) := by
    fun_prop
  have le := ge_of_tendsto' ((cont.tendsto 0).comp small) fun N => D.sum_integral_le_lem_4 hγ hE hp m N rfl
  have hM : 0 ≤ M := integral_nonneg fun s => (even_two_mul m).pow_nonneg s
  simp only [add_zero, one_pow, one_mul, zero_pow two_ne_zero, zero_pow (mul_ne_zero two_ne_zero hm), zero_mul] at le
  exact le.trans (by gcongr; exact D.sum_le_lem_1470 hγ hE)

theorem abs_eq_lem_466 (hp : 3 ≤ p) : ConvexMeasureExactNs2 (D.zmodDef_96 γ E) := fun k => by
  refine ⟨D.integrable_eq_lem_196 hγ hE _, ?_⟩
  induction k with
  | zero => simpa using ((FilteredRingGrading.convex_measure_eq_lem_3834 (D.zmodDef_96 γ E)).trans W.mass).le
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [FilteredRingGrading.integral_eq_lem_364]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    refine (D.integral_le_lem_90 hγ hE hp hm).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) (by positivity)).trans_eq ?_)
    rw [show 2 * (n + 1 + 1) - 1 = 2 * n + 1 + 2 by omega, show 2 * n.succ - 1 = 2 * n + 1 by omega,
      Nat.doubleFactorial_add_two]
    push_cast
    ring
end ConvexMeasureNs90

end PlacedTensorLiouville.MatrixLinearNs370
