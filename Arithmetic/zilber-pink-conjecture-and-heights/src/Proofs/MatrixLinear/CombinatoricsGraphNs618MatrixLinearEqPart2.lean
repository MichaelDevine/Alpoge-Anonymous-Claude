module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod280
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraph482
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticPrime
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618


@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Cone

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D)
  {n : ℕ} {T MatrixLinearNs540 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

namespace MatrixLinearNs2174

theorem matrix_linear_eq_of_zmod_lem_180 {σ : Type} [DecidableEq σ] {m : ℕ} {X Y : σ → towerBound → ZMod m} {ω ω' : towerBound}
    (h : ∀ α, X α ω = Y α ω') (i j : σ) (c : ZMod m) (α : σ) :
    zmodZmodDef_24 X i j c α ω = zmodZmodDef_24 Y i j c α ω' := by
  by_cases hα : α = i
  · rw [hα]; simp [zmodZmodDef_24, h]
  · simp [zmodZmodDef_24, Function.update_of_ne hα, h]

theorem matrix_linear_eq_of_zmod_lem_50 {σ : Type} [DecidableEq σ] {m : ℕ} (X : σ → towerBound → ZMod m) {i j : σ} (hij : i ≠ j)
    (c : ZMod m) (α : σ) (ω : towerBound) : zmodZmodDef_24 (zmodZmodDef_24 X i j c) i j (-c) α ω = X α ω := by
  by_cases hα : α = i
  · rw [hα]; simp [zmodZmodDef_24, Function.update_of_ne hij.symm]
  · simp [zmodZmodDef_24, Function.update_of_ne hα]

theorem sum_exists_lem_184 {ι : Type} (s : Finset ι) (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, card_abs_prod_le_lem (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact le_of_eq (CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun ω ⟨k, hk, _⟩ => by simp at hk)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := A a) (C := fun ω => ∃ k ∈ s, A k ω) fun ω h1 h2 h3 => ?_).trans
      (add_le_add le_rfl ih)
    obtain ⟨k, hk, hA⟩ := h3
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact h1 hA
    · exact h2 ⟨k, hk, hA⟩

theorem zmod_eq_lem_796 (hij : i ≠ j) (E : I → towerBound → ZMod (p ^ n)) (s : Option ℤ) :
    zmodZmodDef_24 E i j (s.elim 0 fun s => (s : ZMod (p ^ n))) (s.elim j fun _ => i) = primeZmodZmodDef_6 E i j s := by
  rcases s with _ | s
  · funext ω; simp [zmodZmodDef_24, primeZmodZmodDef_6, Function.update_of_ne hij.symm]
  · funext ω; simp [zmodZmodDef_24, primeZmodZmodDef_6]

theorem matrix_linear_eq_lem_8494 (s : Option ℤ) :
    ((s.elim j fun _ => i) = i ∨ (s.elim j fun _ => i) = j) ∧
      ((s.elim i fun _ => j) = i ∨ (s.elim i fun _ => j) = j) := by
  rcases s with _ | s <;> simp

theorem abs_zmod_ne_lem_2 (hij : i ≠ j) (s : Option ℤ) : (s.elim i fun _ => j) ≠ (s.elim j fun _ => i) := by
  rcases s with _ | s
  · exact hij
  · exact hij.symm

theorem zmod_eq_lem_910 (hij : i ≠ j) (G : I → towerBound → ZMod (p ^ n)) (s : Option ℤ) :
    ConvexMeasureNs2250 (zmodZmodDef_24 G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) i)
      (zmodZmodDef_24 G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) j) (zmodDef_280 p s)
      (G (s.elim j fun _ => i)) (G (s.elim i fun _ => j)) := by
  rcases s with _ | s
  · refine ⟨!![0, 1; 1, 0], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, zmodZmodDef_24, Function.update_of_ne hij.symm]
    · funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, zmodZmodDef_24]
    · simp [absZmodDef_14, zmodDef_280, zmodZmodDef_24, Function.update_of_ne hij.symm]
  · refine ⟨!![1, (s : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, zmodZmodDef_24, Function.update_of_ne hij.symm]
    · funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, zmodZmodDef_24, Function.update_of_ne hij.symm]
    · rcases n with _ | n'
      · have hs : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        rw [Units.val_one, one_mul]; exact congrArg (zmodZmodDef_58 p 0) (Subsingleton.elim _ _)
      · rw [zmod_eq_lem_938, zmod_eq_lem_938, Units.val_one, one_mul]
        simp [absZmodDef_14, zmodDef_280, zmodZmodDef_24, Function.update_of_ne hij.symm, map_add, map_mul, map_intCast,
          ZMod.natCast_val]

open Classical in
theorem matrix_linear_prop_of_log_card_lem_14 (hij : i ≠ j) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540) (h_le_hyp_5542 : 0 ≤ MatrixLinearNs540)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_eq_hyp_2388 : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E E'' : I → towerBound → ZMod (p ^ n)) (hE : MatrixLinearNs1134 fun ω α => E α ω) (h_step_hyp_398 : MatrixLinearNs1134 fun ω α => E'' α ω)
    (h_coeff_eq_hyp_48 : ∀ (s : ZMod (p ^ n)) α, card_abs_prod_le_lem (fun ω => zmodZmodDef_24 E i j s α ω ≠ zmodZmodDef_24 E'' i j s α ω) ≤
      8 * Fintype.card I * τ)
    (N' : Finset (OnePoint (ZMod p))) (w : OnePoint (ZMod p)) (u : W.M.F) (hu : norm_integral_eq_of_measurable_lem u ≤ 2 * MatrixLinearNs540 * T) :
    norm_integral_eq_of_measurable_lem (Cone.zmodDef_324 N' (Function.update (IsPrimeExistsPred20 (zmodDef_344 S n b E i j)) w u)) ^ 2 ≤
      norm_integral_eq_of_measurable_lem (Cone.zmodDef_324 N' (Function.update (IsPrimeExistsPred20 (zmodDef_344 S n b E'' i j)) w u)) ^ 2 +
        16 * N'.card ^ 2 * MatrixLinearNs540 ^ 2 * T ^ 2 * coreArithmeticDef_620 (8 * Fintype.card I * τ) (3 * T ^ 2) := by
  set ε := 8 * (Fintype.card I : ℝ) * τ with hε
  set φ := coreArithmeticDef_620 ε (3 * T ^ 2) with hφ
  have hε0 : 0 ≤ ε := by positivity
  have h_ne_zero_hyp_34 : 0 ≤ φ := Real.sqrt_nonneg _
  have val_fld_2864 : 0 ≤ T := by linarith
  have h_lt_hyp_82 : ∀ α, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, b α 0 μ ≤ MatrixLinearNs540.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h_le_hyp_5542]; exact val_fld_3706 α 0 μ
  have h_step_hyp_30140 : √(Fintype.card I : ℝ) * coreArithmeticDef_620 ε (n * Real.log p) ≤ T * φ := by
    have h1 : √(Fintype.card I : ℝ) ≤ T := by
      rw [Real.sqrt_le_left val_fld_2864]; nlinarith
    have h2 : coreArithmeticDef_620 ε (n * Real.log p) ≤ φ := by
      simp only [hφ, coreArithmeticDef_620]
      apply Real.sqrt_le_sqrt
      have : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) val_fld_2864
  have hdist : ∀ s : ℤ, dist (zmodDef_344 S n b E i j s) (zmodDef_344 S n b E'' i j s) ≤ 4 * MatrixLinearNs540 * T * φ := by
    intro s
    have := convex_measure_le_of_zmod_lem_22 S b hb h_lt_hyp_82 hij hE h_step_hyp_398 hε0 (by linarith) h_coeff_eq_hyp_48 s
    rw [Real.coe_toNNReal _ h_le_hyp_5542] at this
    calc _ ≤ _ := this
      _ ≤ 4 * MatrixLinearNs540 * (T * φ) := by gcongr
      _ = _ := by ring
  have h_step_hyp_16176 : ∀ (E₀ : I → towerBound → ZMod (p ^ n)), (MatrixLinearNs1134 fun ω α => E₀ α ω) → ∀ s : ℤ,
      norm_integral_eq_of_measurable_lem (zmodDef_344 S n b E₀ i j s) ≤ MatrixLinearNs540 * T := by
    intro E₀ h_step_hyp_40588 s
    have hu := core_arithmetic_eq_of_prime_zmod_lem_6 hij h_step_hyp_40588 (s : ZMod (p ^ n))
    have := Cone.log_card_le_lem_150 S hb h_lt_hyp_82 hu
    rw [Real.coe_toNNReal _ h_le_hyp_5542] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ h_le_hyp_5542)
    rw [Real.sqrt_le_left val_fld_2864]
    have : (Fintype.card I : ℝ) * n * Real.log p ≤ T * T := by
      rw [mul_assoc]; exact mul_le_mul hcard hn (by positivity) val_fld_2864
    nlinarith
  set z := Function.update (IsPrimeExistsPred20 (zmodDef_344 S n b E i j)) w u with hz
  set h_step_hyp_54474 := Function.update (IsPrimeExistsPred20 (zmodDef_344 S n b E'' i j)) w u with h_step_hyp_31188
  have h_diff_hyp_86 : ∀ v, dist (z v) (h_step_hyp_54474 v) ≤ 4 * MatrixLinearNs540 * T * φ := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v = w
    · rw [core_arithmetic_eq_lem_15176, hz, h_step_hyp_31188, Function.update_self, Function.update_self, dist_self]; positivity
    rw [hz, h_step_hyp_31188, Function.update_of_ne core_arithmetic_eq_lem_15176, Function.update_of_ne core_arithmetic_eq_lem_15176]
    cases v with
    | infty => show dist (0 : W.M.F) 0 ≤ _; rw [dist_self]; positivity
    | coe v0 => exact hdist _
  have h_mem_hyp_3560 : ∀ v, norm_integral_eq_of_measurable_lem (z v) + norm_integral_eq_of_measurable_lem (h_step_hyp_54474 v) ≤ 4 * MatrixLinearNs540 * T := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v = w
    · rw [core_arithmetic_eq_lem_15176, hz, h_step_hyp_31188, Function.update_self, Function.update_self]; linarith
    rw [hz, h_step_hyp_31188, Function.update_of_ne core_arithmetic_eq_lem_15176, Function.update_of_ne core_arithmetic_eq_lem_15176]
    cases v with
    | infty =>
      have h0 : norm_integral_eq_of_measurable_lem (0 : W.M.F) = 0 := dist_self _
      show norm_integral_eq_of_measurable_lem (0 : W.M.F) + norm_integral_eq_of_measurable_lem (0 : W.M.F) ≤ _
      rw [h0]; nlinarith [mul_nonneg h_le_hyp_5542 val_fld_2864]
    | coe v0 =>
      change norm_integral_eq_of_measurable_lem (zmodDef_344 S n b E i j (v0.val : ℤ)) + norm_integral_eq_of_measurable_lem (zmodDef_344 S n b E'' i j (v0.val : ℤ)) ≤ _
      have := h_step_hyp_16176 E hE (v0.val : ℤ)
      have := h_step_hyp_16176 E'' h_step_hyp_398 (v0.val : ℤ)
      have : 0 ≤ MatrixLinearNs540 * T := mul_nonneg h_le_hyp_5542 val_fld_2864
      linarith
  have key := sum_le_of_zmod_lem_26 N' z h_step_hyp_54474 OnePoint.infty
  rw [CoreArithmeticNs3182.core_arithmetic_eq_of_zmod_lem_118, CoreArithmeticNs3182.core_arithmetic_eq_of_zmod_lem_118] at key
  have hs1 : ∑ v ∈ N', dist (z v) (h_step_hyp_54474 v) ≤ N'.card * (4 * MatrixLinearNs540 * T * φ) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => h_diff_hyp_86 v
  have det_eq_lem_132 : ∑ v ∈ N', (norm_integral_eq_of_measurable_lem (z v) + norm_integral_eq_of_measurable_lem (h_step_hyp_54474 v)) ≤ N'.card * (4 * MatrixLinearNs540 * T) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => h_mem_hyp_3560 v
  have h_ne_zero_hyp_1336 : 0 ≤ ∑ v ∈ N', dist (z v) (h_step_hyp_54474 v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  have mvpoly_poly_tot_deg_le_lem_206 := mul_le_mul hs1 det_eq_lem_132 (Finset.sum_nonneg fun v _ => add_nonneg dist_nonneg dist_nonneg)
    (by positivity)
  nlinarith [mvpoly_poly_tot_deg_le_lem_206, key]

end MatrixLinearNs2174

end AnalyticZeroFree.Field
