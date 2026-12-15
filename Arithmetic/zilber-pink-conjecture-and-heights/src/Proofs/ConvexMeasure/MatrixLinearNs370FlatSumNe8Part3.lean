module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod192

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (ConvexMeasureExactNs2 convex_measure_eq_lem_924)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] (D : ConvexMeasureNs90 W)
namespace ConvexMeasureNs90
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, ConvexMeasureNs1140 p (γ α))
  {E : σ → towerBound → ZMod p} (hE : MatrixLinearNs1134 fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : FilteredRingGrading.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)))
include rep
omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
private theorem sum_ne_lem_8 (j : σ) :
    Φ.Rep (fun ω => ∑ i, X i ω - X j ω) (D.zmodDef_96 (fun i : {i // i ≠ j} => γ i) fun i => E i) := by
  have e : (fun ω => ∑ i, X i ω - X j ω) = fun ω => ∑ i : {i // i ≠ j}, X i ω := funext fun ω => by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    exact Finset.sum_subtype _ (by simp) _
  rw [e]
  exact sum_mem_of_measurable_lem_6 _ fun i => rep i
private theorem sum_eq_lem_870 (j : σ) : ConvexMeasureNs2174 ν fun ω => ∑ i, X i ω - X j ω :=
  (ConvexMeasureNs2174.core_arithmetic_prop_lem_8 _ fun i _ => D.convex_measure_eq_lem_2966 (hγ i) (hE.mvpoly_poly_eq_lem i) (rep i)).core_arithmetic_prop_lem_12
    (D.convex_measure_eq_lem_2966 (hγ j) (hE.mvpoly_poly_eq_lem j) (rep j))
private theorem convexMeasureDef_242 (j : σ) (n : ℕ) : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
  have hR := hE.tensor_liouville_eq_of_matrix_lem (τ := {i // i ≠ j}) Subtype.val_injective
  have polynomial_rings_eq_lem_7266 := D.convex_measure_eq_lem_2396 (fun i : {i // i ≠ j} => hγ i) hR
  have h_step_hyp_62362 := D.convex_measure_eq_zero_lem_1080 (hγ j) hE (i := Subtype.val) (fun t => t.2) polynomial_rings_eq_lem_7266
  have r := D.sum_ne_lem_8 rep j
  exact D.integral_eq_zero_of_integrable_measurable_lem (hγ j) (hE.mvpoly_poly_eq_lem j) hR.1 polynomial_rings_eq_lem_7266 polynomial_rings_eq_lem_7266 h_step_hyp_62362 h_step_hyp_62362 (rep j) r r
    (F := (·.1 ^ n)) (by fun_prop)
    ((D.convex_measure_eq_lem_2966 (hγ j) (hE.mvpoly_poly_eq_lem j) (rep j)).mul ((D.sum_eq_lem_870 hγ hE rep j).pow n)).integrable_supp_eq_lem
private theorem sum_le_of_convex_lem (hp : 3 ≤ p) (j : σ) (n : ℕ) :
    ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ n ∂ν =
    norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ j) (E j)) ^ 2 * ∫ ω, (∑ i, X i ω - X j ω) ^ n ∂ν := by
  have hO := D.sum_eq_lem_870 hγ hE rep j
  exact FilteredRingGrading.Flat.integral_eq_of_integrable_measurable_lem_8 (rep j) (D.sum_ne_lem_8 rep j) (fun a => D.convex_measure_eq_lem_5594
    (fun i : {i // i ≠ j} => hγ i) (hE.tensor_liouville_eq_of_matrix_lem (Equiv.optionSubtypeNe j).injective) a hp (hγ j))
    (F := (· ^ n)) (by fun_prop)
    (((D.convex_measure_eq_lem_2966 (hγ j) (hE.mvpoly_poly_eq_lem j) (rep j)).pow 2).mul (hO.pow n)).integrable_supp_eq_lem (hO.pow n).integrable_supp_eq_lem
private theorem sum_integral_le_lem_2 (hp : 3 ≤ p) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, ∫ ω, X j ω ^ 2 ∂ν) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ ω, X j ω ^ (2 * m + 2) ∂ν) :=
  sum_integral_le_lem_8 (fun j => D.convex_measure_eq_lem_2966 (hγ j) (hE.mvpoly_poly_eq_lem j) (rep j))
    (fun j => integral_nonneg fun ω => sq_nonneg _) hδ m (D.convexMeasureDef_242 hγ hE rep) fun j =>
      FilteredRingGrading.Flat.finrank_abs_zmod_eq_lem (rep j) ▸ D.sum_le_of_convex_lem hγ hE rep hp j (2 * m)
end Flat

theorem integrable_eq_lem_196 (n : ℕ) : Integrable (fun t : ℝ => t ^ n) (D.zmodDef_96 γ E).schemes_curves_eq_lem_2 := by
  obtain ⟨ν, _, Φ, rep⟩ := D.convex_measure_exists_lem_52 hE (·) γ hγ
  exact (FilteredRingGrading.Flat.integrable_eq_lem_170 (sum_mem_of_measurable_lem_6 _ rep) (by fun_prop)).2
    ((ConvexMeasureNs2174.core_arithmetic_prop_lem_8 _ fun i _ => D.convex_measure_eq_lem_2966 (hγ i) (hE.mvpoly_poly_eq_lem i) (rep i)).pow n).integrable_supp_eq_lem
theorem sum_le_lem_1470 : ∑ α, norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) ^ 2 ≤ norm_integral_eq_of_measurable_lem (D.zmodDef_96 γ E) ^ 2 := by
  obtain ⟨ν, _, Φ, rep⟩ := D.convex_measure_exists_lem_52 hE (·) γ hγ
  have hX := fun α => D.convex_measure_eq_lem_2966 (hγ α) (hE.mvpoly_poly_eq_lem α) (rep α)
  have hU := ConvexMeasureNs2174.core_arithmetic_prop_lem_8 Finset.univ fun α _ => hX α
  rw [zmodDef_96, FilteredRingGrading.Flat.finrank_abs_zmod_eq_lem (sum_mem_of_measurable_lem_6 Finset.univ rep)]
  refine le_of_eq ?_
  calc ∑ α, norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) ^ 2 = ∑ α, ∫ ω, ω α * ∑ i, ω i ∂ν :=
        Finset.sum_congr rfl fun α _ => ?_
    _ = _ := by
      rw [← integral_finsetSum _ fun α _ => ((hX α).mul hU).integrable_supp_eq_lem]
      simp only [← Finset.sum_mul, sq]
  rw [FilteredRingGrading.Flat.finrank_abs_zmod_eq_lem (rep α), eq_comm, ← sub_eq_zero,
    ← integral_sub ((hX α).mul hU).integrable_supp_eq_lem ((hX α).pow 2).integrable_supp_eq_lem]
  simpa [mul_sub, sq] using D.convexMeasureDef_242 hγ hE rep α 1
omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
private theorem convex_measure_eq_of_zmod_lem_212 (α : σ) {e e' : towerBound → ZMod p} (he : MatrixLinearNs1134 e) (matrix_linear_eq_zero_lem_1192 : MatrixLinearNs1134 e') :
    (D.zmod_eq_of_measurable_lem_2 (γ α) e).schemes_curves_eq_lem_2 = (D.zmod_eq_of_measurable_lem_2 (γ α) e').schemes_curves_eq_lem_2 := by
  obtain ⟨g, hg⟩ := conj' he.1 matrix_linear_eq_zero_lem_1192.1 fun c => (he.2 c).trans (matrix_linear_eq_zero_lem_1192.2 c).symm
  rw [← hg, ← D.eqv (γ α) (hγ α) g e he]
  exact (convex_measure_eq_lem_924 g _).1.symm
theorem sum_integral_le_lem_4 (hp : 3 ≤ p) (m N : ℕ) {t : ℝ} (ht : t = ((p : ℝ) ^ N)⁻¹) :
    ∫ s, s ^ (2 * m + 2) ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2 ≤ (2 * m + 1) * ((1 + t) ^ (2 * m) *
      ((∑ α, norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) ^ 2) * ∫ s, s ^ (2 * m) ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2) +
        (t ^ 2 + t) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.zmod_eq_of_measurable_lem_2 (γ α) (E α)).schemes_curves_eq_lem_2) := by
  have u0 : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) N
  have t0 : 0 < t := ht ▸ inv_pos.2 u0
  generalize hq : p ^ (4 * N) = q
  obtain ⟨E', h_exp_le_hyp_114⟩ := zmod_eq_of_prime_lem_20 p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ :=
    D.power_2 (fun _ => q) (fun _ => hq ▸ pow_pos (Fact.out : p.Prime).pos _) hE h_exp_le_hyp_114
  generalize hc : (NNReal.sqrt q)⁻¹ = c
  have matrix_linear_prop_of_prime_lem_26 : (c : ℝ) = t ^ 2 := by
    rw [← hc, NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, ← hq, Nat.cast_pow, ht,
      show (p : ℝ) ^ (4 * N) = (((p : ℝ) ^ N) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
      inv_pow]
  have e1 : (c : ℝ) ^ 2 * q = 1 := by
    rw [matrix_linear_prop_of_prime_lem_26, ht, ← hq, Nat.cast_pow, ← mul_inv_cancel₀ (pow_ne_zero 4 u0.ne')]
    ring
  have law := (convex_measure_eq_lem_1608 φ hφ (core_arithmetic_prop_lem_1546 Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))).trans
    (convex_measure_eq_lem_1608 ψ hψ _).symm
  simp only [convex_measure_eq_lem_2378, hx, hc,
    D.convex_measure_eq_lem_7508 (hγ _) (h_exp_le_hyp_114.mvpoly_poly_eq_lem _) (n := 2 * N) (hq.symm.trans (by ring))] at law
  obtain ⟨ν, _, Φ, rep⟩ := D.convex_measure_exists_lem_52 h_exp_le_hyp_114 (·) (fun j => γ j.1) fun j => hγ j.1
  have core_arithmetic_iff_lem_726 : ∀ k : ℕ, ∫ s, s ^ k ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2 = ∫ ω, (∑ j, (c : ℝ) * ω j) ^ k ∂ν := fun k => by
    rw [zmodDef_96, law, FilteredRingGrading.Flat.integral_eq_lem_160
      (sum_mem_of_measurable_lem_6 _ fun α => Φ.smul c (sum_mem_of_measurable_lem_6 _ fun l => rep ⟨α, l⟩)) (F := (· ^ k)) (by fun_prop)]
    simp only [Fintype.sum_sigma, Finset.mul_sum]
  have mvpoly_poly_le_lem_86 : ∀ (j : Σ _ : σ, Fin q) k, ∫ ω, ((c : ℝ) * ω j) ^ k ∂ν =
      (c : ℝ) ^ k * ∫ s, s ^ k ∂(D.zmod_eq_of_measurable_lem_2 (γ j.1) (E j.1)).schemes_curves_eq_lem_2 := fun j k => by
    rw [← D.convex_measure_eq_of_zmod_lem_212 hγ j.1 (h_exp_le_hyp_114.mvpoly_poly_eq_lem j) (hE.mvpoly_poly_eq_lem j.1), FilteredRingGrading.Flat.integral_eq_lem_160 (rep j) (F := (· ^ k))
      (by fun_prop), ← integral_const_mul]
    simp only [mul_pow]
  have key := D.sum_integral_le_lem_2 (X := fun j (ω : _ → ℝ) => c * ω j) (fun j => (hγ j.1).smul c) h_exp_le_hyp_114
    (fun j => by rw [D.smul (hγ j.1) (h_exp_le_hyp_114.mvpoly_poly_eq_lem j) c]; exact Φ.smul c (rep j)) hp t0 m
  simp only [mvpoly_poly_le_lem_86, Fintype.sum_sigma, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at key
  rw [← mul_assoc ((c : ℝ) ^ 2), e1, one_mul, ← mul_assoc ((c : ℝ) ^ (2 * m + 2)), show (c : ℝ) ^
    (2 * m + 2) * q = c ^ (2 * m) by linear_combination (c : ℝ) ^ (2 * m) * e1] at key
  simp only [core_arithmetic_iff_lem_726, FilteredRingGrading.integral_eq_lem_364, Fintype.sum_sigma, ← Finset.mul_sum]
  refine key.trans_eq ?_
  rw [show t ^ 2 + t = (1 + t⁻¹) * c by
    rw [matrix_linear_prop_of_prime_lem_26, add_mul, one_mul, sq, ← mul_assoc, inv_mul_cancel₀ t0.ne', one_mul], mul_pow]
  ring
theorem integral_le_lem_90 (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2 ≤
    (2 * m + 1) * (norm_integral_eq_of_measurable_lem (D.zmodDef_96 γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.zmodDef_96 γ E).schemes_curves_eq_lem_2) := by
  have ht : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have key : ∀ a b r : ℝ, (∀ N : ℕ, a ≤ (fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * b +
      (t ^ 2 + t) ^ (2 * m) * r)) ((p : ℝ) ^ N)⁻¹) → a ≤ (2 * m + 1) * b := fun a b r h =>
    (ge_of_tendsto' (((by fun_prop : Continuous fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * b +
      (t ^ 2 + t) ^ (2 * m) * r)).tendsto 0).comp ht) h).trans_eq (by simp [hm])
  exact (key _ _ _ fun N => D.sum_integral_le_lem_4 hγ hE hp m N rfl).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (D.sum_le_lem_1470 hγ hE)
      (integral_nonneg fun s => (even_two_mul m).pow_nonneg s)) (by positivity))
theorem abs_eq_lem_466 (hp : 3 ≤ p) : ConvexMeasureExactNs2 (D.zmodDef_96 γ E) := fun k => ⟨D.integrable_eq_lem_196 hγ hE _, by
  induction k with
  | zero => simp [(FilteredRingGrading.convex_measure_eq_lem_3834 (D.zmodDef_96 γ E)).trans W.mass]
  | succ k ih =>
    rcases k with _ | k
    · simp [FilteredRingGrading.integral_eq_lem_364]
    refine (D.integral_le_lem_90 hγ hE hp k.succ_ne_zero).trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (by positivity)) (by positivity)).trans_eq ?_
    rw [show 2 * (k + 1 + 1) - 1 = 2 * k + 1 + 2 by omega,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_two]
    push_cast
    ring⟩
end ConvexMeasureNs90

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
