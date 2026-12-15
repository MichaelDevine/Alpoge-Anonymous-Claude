import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (Space2 matrixNormSumDef)

private def wittSubspaceDef_260 {N r : ℕ} (ξ : Fin r → Space2 N) (v : Space2 N) : ℝ :=
  ∑ i, (Real.log (matrixNormSumDef (v - ξ i)) - Real.log (1 + matrixNormSumDef v))

private lemma convex_measure_ne_zero_lem_140 {N : ℕ} (v : Space2 N) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma norm_le_lem_590 {N : ℕ} (v : Space2 N) : matrixNormSumDef (-v) = matrixNormSumDef v := by
  unfold Hyperbolic.matrixNormSumDef
  simp

private lemma norm_sum_le_lem_18 {N : ℕ} (v : Space2 N) : matrixNormSumDef v ≤ N * ‖v‖ ^ 2 := by
  unfold Hyperbolic.matrixNormSumDef
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma sqrt_norm_le_lem_6 {N : ℕ} (v : Space2 N) : ‖v‖ ^ 2 ≤ matrixNormSumDef v := by
  have h : ‖v‖ ≤ Real.sqrt (matrixNormSumDef v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    have hi : ‖v i‖ ^ 2 ≤ matrixNormSumDef v :=
      Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [abs_of_nonneg (norm_nonneg (v i))] using Real.abs_le_sqrt hi
  calc ‖v‖ ^ 2 ≤ Real.sqrt (matrixNormSumDef v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = matrixNormSumDef v := Real.sq_sqrt (convex_measure_ne_zero_lem_140 v)

private lemma norm_le_lem_166 {N : ℕ} (a b : Space2 N) : matrixNormSumDef (a - b) ≤ 2 * matrixNormSumDef a + 2 * matrixNormSumDef b := by
  unfold Hyperbolic.matrixNormSumDef
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(a - b) i‖ ≤ ‖a i‖ + ‖b i‖ := by simpa using norm_sub_le (a i) (b i)
  nlinarith [norm_nonneg ((a - b) i), norm_nonneg (a i), norm_nonneg (b i), sq_nonneg (‖a i‖ - ‖b i‖)]

private lemma core_arithmetic_le_lem_1090 {N : ℕ} (v b : Space2 N) : matrixNormSumDef (v - b) ≤ 2 * (1 + matrixNormSumDef b) * (1 + matrixNormSumDef v) := by
  have := norm_le_lem_166 v b
  nlinarith [convex_measure_ne_zero_lem_140 v, convex_measure_ne_zero_lem_140 b, mul_nonneg (convex_measure_ne_zero_lem_140 v) (convex_measure_ne_zero_lem_140 b)]

private lemma matrix_linear_le_lem_718 {N : ℕ} (v b : Space2 N) : 1 + matrixNormSumDef v ≤ 2 * (1 + matrixNormSumDef b) * (1 + matrixNormSumDef (v - b)) := by
  have h := norm_le_lem_166 (v - b) (-b)
  rw [sub_neg_eq_add, sub_add_cancel, norm_le_lem_590] at h
  nlinarith [convex_measure_ne_zero_lem_140 (v - b), convex_measure_ne_zero_lem_140 b, mul_nonneg (convex_measure_ne_zero_lem_140 (v - b)) (convex_measure_ne_zero_lem_140 b)]

private lemma exp_prod_eq_lem_2 {N r : ℕ} (ξ : Fin r → Space2 N) (v : Space2 N) (core_arithmetic_eq_lem_15176 : ∀ i, 0 < matrixNormSumDef (v - ξ i)) :
    Real.exp (wittSubspaceDef_260 ξ v) = ∏ i, matrixNormSumDef (v - ξ i) / (1 + matrixNormSumDef v) := by
  have h1 : 0 < 1 + matrixNormSumDef v := by linarith [convex_measure_ne_zero_lem_140 v]
  unfold wittSubspaceDef_260
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.exp_sub, Real.exp_log (core_arithmetic_eq_lem_15176 i), Real.exp_log h1]

private lemma log_sum_le_lem_162 {N r : ℕ} (ξ : Fin r → Space2 N) (v : Space2 N) (core_arithmetic_eq_lem_15176 : ∀ i, 0 < matrixNormSumDef (v - ξ i)) :
    wittSubspaceDef_260 ξ v ≤ ∑ j, Real.log (2 * (1 + matrixNormSumDef (ξ j))) ∧
      ∀ i, wittSubspaceDef_260 ξ v ≤ Real.log (matrixNormSumDef (v - ξ i)) + ∑ j, Real.log (2 * (1 + matrixNormSumDef (ξ j))) := by
  have h_eq_hyp_9214 : 0 < 1 + matrixNormSumDef v := by linarith [convex_measure_ne_zero_lem_140 v]
  have h_abs_hyp_36 : ∀ j, Real.log (matrixNormSumDef (v - ξ j)) - Real.log (1 + matrixNormSumDef v) ≤ Real.log (2 * (1 + matrixNormSumDef (ξ j))) := by
    intro j
    have hK : 0 < 2 * (1 + matrixNormSumDef (ξ j)) := by linarith [convex_measure_ne_zero_lem_140 (ξ j)]
    rw [sub_le_iff_le_add, ← Real.log_mul hK.ne' h_eq_hyp_9214.ne']
    exact Real.log_le_log (core_arithmetic_eq_lem_15176 j) (core_arithmetic_le_lem_1090 v (ξ j))
  have hK : ∀ j, 0 ≤ Real.log (2 * (1 + matrixNormSumDef (ξ j))) := fun j =>
    Real.log_nonneg (by linarith [convex_measure_ne_zero_lem_140 (ξ j)])
  have hle : ∀ j, Real.log (matrixNormSumDef (v - ξ j)) - Real.log (1 + matrixNormSumDef v) ≤ Real.log (matrixNormSumDef (v - ξ j)) := fun j => by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + matrixNormSumDef v by linarith [convex_measure_ne_zero_lem_140 v])
    linarith
  unfold wittSubspaceDef_260
  refine ⟨Finset.sum_le_sum fun j _ => h_abs_hyp_36 j, fun i => ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h2 : ∑ j ∈ Finset.univ.erase i, (Real.log (matrixNormSumDef (v - ξ j)) - Real.log (1 + matrixNormSumDef v)) ≤
      ∑ j, Real.log (2 * (1 + matrixNormSumDef (ξ j))) :=
    (Finset.sum_le_sum fun j _ => h_abs_hyp_36 j).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => hK j)
  linarith [hle i]

private lemma exp_norm_exists_lem_4 {N r : ℕ} (ξ : Fin r → Space2 N) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c > (0 : ℝ), ∀ v, (∀ i, 0 < matrixNormSumDef (v - ξ i)) →
      ((∀ j, ρ ≤ ‖v - ξ j‖) → c ≤ Real.exp (wittSubspaceDef_260 ξ v)) ∧
      ∀ i, ‖v - ξ i‖ < ρ → (∀ j, j ≠ i → ρ ≤ ‖v - ξ j‖) → c * ‖v - ξ i‖ ^ 2 ≤ Real.exp (wittSubspaceDef_260 ξ v) := by
  have hK : ∀ j, 0 < 2 * (1 + matrixNormSumDef (ξ j)) := fun j => by linarith [convex_measure_ne_zero_lem_140 (ξ j)]
  have h_le_hyp_5268 : 0 < ρ ^ 2 := pow_pos hρ 2
  have h_lt_hyp_844 : 0 < 1 + N * ρ ^ 2 := by positivity
  set b : Fin r → ℝ := fun j =>
    min (ρ ^ 2 / ((1 + ρ ^ 2) * (2 * (1 + matrixNormSumDef (ξ j))))) (1 / (2 * (1 + matrixNormSumDef (ξ j)) * (1 + N * ρ ^ 2))) with h_step_hyp_47810
  have hb : ∀ j, 0 < b j := fun j =>
    lt_min (div_pos h_le_hyp_5268 (mul_pos (by positivity) (hK j))) (div_pos one_pos (mul_pos (hK j) h_lt_hyp_844))
  refine ⟨∏ j, b j, Finset.prod_pos fun j _ => hb j, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  rw [exp_prod_eq_lem_2 ξ v core_arithmetic_eq_lem_15176]
  have hfac : ∀ j, matrixNormSumDef (v - ξ j) / (2 * (1 + matrixNormSumDef (ξ j)) * (1 + matrixNormSumDef (v - ξ j))) ≤ matrixNormSumDef (v - ξ j) / (1 + matrixNormSumDef v) :=
    fun j => div_le_div_of_nonneg_left (core_arithmetic_eq_lem_15176 j).le (by linarith [convex_measure_ne_zero_lem_140 v]) (matrix_linear_le_lem_718 v (ξ j))
  have h_norm_le_hyp_172 : ∀ j, ρ ≤ ‖v - ξ j‖ → b j ≤ matrixNormSumDef (v - ξ j) / (1 + matrixNormSumDef v) := by
    intro j hj
    have ht : ρ ^ 2 ≤ matrixNormSumDef (v - ξ j) := (pow_le_pow_left₀ hρ.le hj 2).trans (sqrt_norm_le_lem_6 _)
    refine (min_le_left _ _).trans (le_trans ?_ (hfac j))
    rw [div_le_div_iff₀ (mul_pos (by positivity) (hK j)) (mul_pos (hK j) (by linarith))]
    nlinarith [hK j]
  have h_step_hyp_47996 : ∀ j, ‖v - ξ j‖ < ρ → b j * ‖v - ξ j‖ ^ 2 ≤ matrixNormSumDef (v - ξ j) / (1 + matrixNormSumDef v) := by
    intro j hj
    have core_arithmetic_eq_lem_1284 : matrixNormSumDef (v - ξ j) ≤ N * ρ ^ 2 :=
      (norm_sum_le_lem_18 _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hj.le 2) (Nat.cast_nonneg _))
    have polynomial_rings_eq_lem_2624 : ‖v - ξ j‖ ^ 2 ≤ matrixNormSumDef (v - ξ j) := sqrt_norm_le_lem_6 _
    refine le_trans ?_ (hfac j)
    calc b j * ‖v - ξ j‖ ^ 2 ≤ 1 / (2 * (1 + matrixNormSumDef (ξ j)) * (1 + N * ρ ^ 2)) * matrixNormSumDef (v - ξ j) :=
          mul_le_mul (min_le_right _ _) polynomial_rings_eq_lem_2624 (sq_nonneg _) (div_pos one_pos (mul_pos (hK j) h_lt_hyp_844)).le
      _ ≤ matrixNormSumDef (v - ξ j) / (2 * (1 + matrixNormSumDef (ξ j)) * (1 + matrixNormSumDef (v - ξ j))) := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (core_arithmetic_eq_lem_15176 j).le (mul_pos (hK j) (by linarith [core_arithmetic_eq_lem_15176 j]))
          (mul_le_mul_of_nonneg_left (by linarith) (hK j).le)
  have hq : ∀ j, 0 ≤ matrixNormSumDef (v - ξ j) / (1 + matrixNormSumDef v) := fun j => div_nonneg (core_arithmetic_eq_lem_15176 j).le (by linarith [convex_measure_ne_zero_lem_140 v])
  refine ⟨fun core_arithmetic_eq_lem_7230 => Finset.prod_le_prod₀ (fun j _ => (hb j).le) fun j _ => h_norm_le_hyp_172 j (core_arithmetic_eq_lem_7230 j), fun i hi h_norm_ne_hyp => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => matrixNormSumDef (v - ξ j) / (1 + matrixNormSumDef v)) (Finset.mem_univ i)]
  calc b i * (∏ j ∈ Finset.univ.erase i, b j) * ‖v - ξ i‖ ^ 2
        = (b i * ‖v - ξ i‖ ^ 2) * ∏ j ∈ Finset.univ.erase i, b j := by ring
    _ ≤ matrixNormSumDef (v - ξ i) / (1 + matrixNormSumDef v) * ∏ j ∈ Finset.univ.erase i, matrixNormSumDef (v - ξ j) / (1 + matrixNormSumDef v) :=
        mul_le_mul (h_step_hyp_47996 i hi)
          (Finset.prod_le_prod₀ (fun j _ => (hb j).le) fun j hj => h_norm_le_hyp_172 j (h_norm_ne_hyp j (Finset.ne_of_mem_erase hj)))
          (Finset.prod_nonneg fun j _ => (hb j).le) (hq i)

private lemma matrix_linear_eq_lem_8074 {X : Type} [TopologicalSpace X] {N : ℕ} (U : MatrixLinearNs626 X N) : U.AbelianHeightsNs8 id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, (Homeomorph.prodUnique _ Unit).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private lemma matrix_linear_eventually_of_mvpoly_poly_lem_6 (l : CoreArithmeticNs134) {X : Type} [TopologicalSpace X] {N : ℕ} (U : MatrixLinearNs626 X N) (hU : U.IsMvpolyPolyAbsNeZeroPred2)
    {φ : X → ℝ} (hφ : U.ConvexMeasureAlgebraNs φ) {ξ : Space2 N} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ c : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.abs_le_lem_6 ζ, φ x ≤ c := by
  obtain ⟨a, C, hC⟩ := ((l.matrix_linear_prop_of_norm_lem_16 N X U hU).2.2.2.2.2.2.2.2 φ hφ).2
  set G : Space2 N → ℝ := fun ζ => a * ((U.Δ.totalDegree + 1) * Real.log (1 + matrixNormSumDef ζ) -
    Real.log ‖MvPolynomial.eval ζ U.Δ‖) + C
  have h_step_hyp_41780 : Continuous fun ζ : Space2 N => matrixNormSumDef ζ := by
    unfold Hyperbolic.matrixNormSumDef; fun_prop
  have hpos : (1 : ℝ) + matrixNormSumDef ξ ≠ 0 := by
    have : 0 ≤ matrixNormSumDef ξ := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  have hG : ContinuousAt G ξ := by
    refine ContinuousAt.add (ContinuousAt.mul continuousAt_const (ContinuousAt.sub ?_ ?_)) continuousAt_const
    · exact continuousAt_const.mul ((continuousAt_const.add h_step_hyp_41780.continuousAt).log hpos)
    · exact ((MvPolynomial.continuous_eval U.Δ).continuousAt.norm).log (norm_ne_zero_iff.mpr hξ)
  refine ⟨G ξ + 1, ?_⟩
  filter_upwards [hG.eventually (gt_mem_nhds (lt_add_one (G ξ)))] with ζ hζ x hx
  obtain ⟨h_mem_hyp_2324, hxp⟩ := hx
  have hxp : U.p x = ζ := hxp
  have h := hC x h_mem_hyp_2324
  simp only [MatrixLinearNs626.α, hxp] at h
  linarith

private lemma matrix_linear_eq_lem_478 (l : CoreArithmeticNs134) {X : Type} [TopologicalSpace X] {n r : ℕ} (U : MatrixLinearNs626 X (n + 1))
    (hU : U.IsMatrixLinearEqPred1430) (ξ : Fin r → Space2 (n + 1)) :
    ∃ V : MatrixLinearNs626 X (n + 1), U.IsCoeffEqZeroPred6 V 1 ∧ V.p = U.p ∧ ∀ x ∈ V.Ω, ∀ i, 0 < matrixNormSumDef (U.p x - ξ i) := by
  classical
  set Q : MvPolynomial (Fin (n + 1)) ℂ := ∏ i, (MvPolynomial.X 0 - MvPolynomial.C (ξ i 0)) with hQ
  have h_step_hyp_2500 : ∀ v : Space2 (n + 1), MvPolynomial.eval v Q = ∏ i, (v 0 - ξ i 0) := fun v => by
    simp [hQ]
  have absDef_164 : U.MatrixLinearNs1264 fun x => ∏ i, (U.p x 0 - ξ i 0) := by
    have := (l.matrix_linear_prop_of_norm_lem_16 (n + 1) X U hU.1).1 Q
    simpa only [h_step_hyp_2500] using this
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun i => ξ i 0)
    intro h
    have h' := h_step_hyp_2500 (fun _ => c)
    rw [h, map_zero] at h'
    refine (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr ?_) h'.symm
    rintro rfl
    exact hc (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v, MvPolynomial.eval v (U.Δ * Q) ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    exact mul_ne_zero hU.1.1 h_ne_zero_hyp_604 (MvPolynomial.funext fun v => by simpa using h v)
  rw [map_mul] at core_arithmetic_eq_lem_15176
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have h_exists_hyp_148 := l.deriv_sum_eq_of_analytic_lem (n + 1) X U hU.1
  have IsPolyCoeffNatDegLePred6 : 0 < U.deg_ne_lem := by
    rw [← h_exists_hyp_148.2.1 (U.p x₀) (hU.1.2.1 x₀ hx₀)]
    exact (Set.ncard_pos (hU.1.2.2.2 _)).mpr ⟨x₀, hx₀, rfl⟩
  have coeff_ne_zero_of_val_lem : (U.abs_le_lem_6 v).Nonempty := by
    rw [← Set.ncard_pos (hU.1.2.2.2 v), h_exists_hyp_148.2.1 v (left_ne_zero_of_mul core_arithmetic_eq_lem_15176)]
    exact IsPolyCoeffNatDegLePred6
  obtain ⟨x, h_mem_hyp_2324, hxp⟩ := coeff_ne_zero_of_val_lem
  have hxp : U.p x = v := hxp
  obtain ⟨V, hUV, hp, hg⟩ := (l.val_fld_3178 (n + 1) X U _ hU absDef_164
    ⟨x, h_mem_hyp_2324, by rw [hxp, ← h_step_hyp_2500]; exact right_ne_zero_of_mul core_arithmetic_eq_lem_15176⟩).1
  refine ⟨V, hUV, hp, fun y hy i => ?_⟩
  have hi : U.p y 0 - ξ i 0 ≠ 0 := Finset.prod_ne_zero_iff.mp (hg y hy) i (Finset.mem_univ i)
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨0, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (by simpa using hi)) 2⟩

private lemma matrix_linear_prop_lem_730 (l : CoreArithmeticNs134) {X : Type} [TopologicalSpace X] {N r : ℕ} (V : MatrixLinearNs626 X N)
    (hV : V.IsMvpolyPolyAbsNeZeroPred2) (ξ : Fin r → Space2 N) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < matrixNormSumDef (V.p x - ξ i)) :
    V.MatrixLinearNs48 (wittSubspaceDef_260 ξ ∘ V.p) := by
  classical
  obtain ⟨matrix_linear_eq_of_mvpoly_poly_lem_444, -, -, -, -, h_val_hyp_4, h_step_hyp_28690, h_step_hyp_57762, -⟩ := l.matrix_linear_prop_of_norm_lem_16 N X V hV
  have hsum : ∀ (s : Finset (Fin r)) (B : Fin r → X → ℝ), (∀ i, V.MatrixLinearNs220 (B i)) → V.MatrixLinearNs220 (∑ i ∈ s, B i) := by
    intro s B hB
    induction s using Finset.induction_on with
    | empty => simpa using h_val_hyp_4
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact h_step_hyp_57762 _ _ (hB a) ih
  refine ⟨∑ i, fun x => Real.log (matrixNormSumDef (V.p x - ξ i)), ∑ _i : Fin r, V.α,
    hsum _ _ fun i => ?_, hsum _ _ fun _ => h_step_hyp_28690, ?_⟩
  · refine ⟨N, fun j x => V.p x j - ξ i j, fun j => ?_, fun x hx => ⟨hpos x hx i, rfl⟩⟩
    have h := matrix_linear_eq_of_mvpoly_poly_lem_444 (MvPolynomial.X j - MvPolynomial.C (ξ i j))
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at h
    exact h
  · funext x
    simp [wittSubspaceDef_260, MatrixLinearNs626.α, Finset.sum_apply, Finset.sum_sub_distrib]

private lemma core_arithmetic_eq_lem_266 (l : CoreArithmeticNs134) {X : Type} [TopologicalSpace X] {n r : ℕ} (U V : MatrixLinearNs626 X (n + 1))
    (hU : U.IsMatrixLinearEqPred1430) (hUV : U.IsCoeffEqZeroPred6 V 1) (ξ : Fin r → Space2 (n + 1))
    (hξ : ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < matrixNormSumDef (U.p x - ξ i))
    (Λ : X → ℝ) (μ : ℕ) (hΛ : U.ConvexMeasureAlgebraNs Λ) (f : X → ℂ) (hf : f ∈ V.core_arithmetic_eq_lem_244 (Λ + (μ : ℝ) • (wittSubspaceDef_260 ξ ∘ U.p))) :
    ∃ g ∈ U.core_arithmetic_eq_lem_244 Λ, EqOn g f V.Ω ∧ ∀ i, U.IsMvpolyPolyNeZeroPred8 g (ξ i) μ := by
  obtain ⟨h_step_hyp_33270, core_arithmetic_eq_zero_lem_46, C, hC⟩ := hf
  set c0 : ℝ := ∑ j, Real.log (2 * (1 + matrixNormSumDef (ξ j))) with hc0
  obtain ⟨h, hh, h_ne_zero_hyp_820, -⟩ := hUV.2.2.1
  have hVU : V.Ω ⊆ U.Ω := fun x hx => by rw [h_ne_zero_hyp_820] at hx; exact hx.1
  set C' : ℝ := max C 0 with hC'
  have h_le_hyp_15100 : 0 ≤ C' := le_max_right _ _
  have hbound : ∀ x ∈ V.Ω, ‖f x‖ ^ 2 ≤ C' * Real.exp (Λ x + μ * wittSubspaceDef_260 ξ (U.p x)) := by
    intro x hx
    have hx' := hC x hx
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] at hx'
    exact hx'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h_eq_hyp_6708 : ∀ x ∈ V.Ω, wittSubspaceDef_260 ξ (U.p x) ≤ c0 ∧
      ∀ i, wittSubspaceDef_260 ξ (U.p x) ≤ Real.log (matrixNormSumDef (U.p x - ξ i)) + c0 :=
    fun x hx => log_sum_le_lem_162 ξ (U.p x) (hpos x hx)
  have h_cont_hyp_40 : f ∈ (V.pull id).core_arithmetic_eq_lem_244 Λ := by
    refine ⟨h_step_hyp_33270, core_arithmetic_eq_zero_lem_46, C' * Real.exp (μ * c0), fun x hx => (hbound x hx).trans ?_⟩
    rw [mul_assoc, ← Real.exp_add]
    have h1 := mul_le_mul_of_nonneg_left (h_eq_hyp_6708 x hx).1 (Nat.cast_nonneg μ : (0 : ℝ) ≤ μ)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) h_le_hyp_15100
  obtain ⟨-, -, -, hcov⟩ := l.change (n + 1) X U V 1 hU hUV
  obtain ⟨-, -, -, -, hφ⟩ := hcov X id 1 (matrix_linear_eq_lem_8074 U)
  have h_cont_hyp_170 : ContinuousOn Λ U.Ω := ((l.matrix_linear_prop_of_norm_lem_16 (n + 1) X U hU.1).2.2.2.2.2.2.2.2 Λ hΛ).1
  obtain ⟨-, schemes_curves_eq_lem_3492, -, -⟩ := hφ Λ h_cont_hyp_170
  obtain ⟨g, hg, hgf⟩ := schemes_curves_eq_lem_3492 f h_cont_hyp_40
  have hg' : g ∈ U.core_arithmetic_eq_lem_244 Λ := hg
  obtain ⟨hpc, -, -, -, -, hcont, h_cont_eq_hyp, -⟩ := l.deriv_sum_eq_of_analytic_lem (n + 1) X U hU.1
  have matrix_linear_mem_lem_2216 : ContinuousOn g U.Ω := hcont g hg'.1
  obtain ⟨x₀, hx₀⟩ := hUV.2.1
  rw [h_ne_zero_hyp_820] at hx₀
  have polynomial_rings_eq_lem_148 : U.Ω ⊆ closure V.Ω := by
    rw [h_ne_zero_hyp_820]; exact (h_cont_eq_hyp hU.2.isPreconnected h hh.1 ⟨x₀, hx₀.1, hx₀.2⟩).1
  refine ⟨g, hg', hgf, fun i => ?_⟩
  obtain ⟨h_cont_mem_hyp_6, h_card_le_hyp_218⟩ := matrix_linear_eventually_of_mvpoly_poly_lem_6 l U hU.1 hΛ (hξ i)
  obtain ⟨s, hs, h_sum_mem_hyp_46⟩ := h_card_le_hyp_218.exists_mem
  obtain ⟨t, primeSpectrumIdealPrimeDef, ht, h_mem_hyp_2308⟩ := _root_.mem_nhds_iff.1 hs
  set D : ℝ := C' * (Real.exp h_cont_mem_hyp_6 * (Real.exp (μ * c0) * ((n + 1 : ℕ) : ℝ) ^ μ)) with hD
  have hD0 : 0 ≤ D := by positivity
  have h_sqrt_norm_le_hyp : ∀ x ∈ V.Ω, U.p x ∈ t → ‖g x‖ ≤ Real.sqrt D * ‖U.p x - ξ i‖ ^ μ := by
    intro x hx matrix_linear_exists_lem_288
    have h_le_hyp_1126 : Λ x ≤ h_cont_mem_hyp_6 := h_sum_mem_hyp_46 (U.p x) (primeSpectrumIdealPrimeDef matrix_linear_exists_lem_288) x ⟨hVU hx, rfl⟩
    have hnpos := hpos x hx i
    have h_eq_hyp_3674 := (h_eq_hyp_6708 x hx).2 i
    have hsq : ‖g x‖ ^ 2 ≤ D * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by
      rw [hgf hx]
      refine (hbound x hx).trans ?_
      have h2 := mul_le_mul_of_nonneg_left h_eq_hyp_3674 (Nat.cast_nonneg μ : (0 : ℝ) ≤ μ)
      have e1 : Real.exp (Λ x + μ * wittSubspaceDef_260 ξ (U.p x)) ≤
          Real.exp h_cont_mem_hyp_6 * (Real.exp (μ * c0) * matrixNormSumDef (U.p x - ξ i) ^ μ) := by
        calc Real.exp (Λ x + μ * wittSubspaceDef_260 ξ (U.p x))
            ≤ Real.exp (h_cont_mem_hyp_6 + (μ * c0 + μ * Real.log (matrixNormSumDef (U.p x - ξ i)))) :=
              Real.exp_le_exp.2 (by linarith)
          _ = Real.exp h_cont_mem_hyp_6 * (Real.exp (μ * c0) * matrixNormSumDef (U.p x - ξ i) ^ μ) := by
              rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hnpos]
      have e2 : matrixNormSumDef (U.p x - ξ i) ^ μ ≤ ((n + 1 : ℕ) : ℝ) ^ μ * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by
        calc matrixNormSumDef (U.p x - ξ i) ^ μ ≤ (((n + 1 : ℕ) : ℝ) * ‖U.p x - ξ i‖ ^ 2) ^ μ :=
              pow_le_pow_left₀ hnpos.le (norm_sum_le_lem_18 _) μ
          _ = ((n + 1 : ℕ) : ℝ) ^ μ * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by ring
      calc C' * Real.exp (Λ x + μ * wittSubspaceDef_260 ξ (U.p x))
          ≤ C' * (Real.exp h_cont_mem_hyp_6 * (Real.exp (μ * c0) * matrixNormSumDef (U.p x - ξ i) ^ μ)) :=
            mul_le_mul_of_nonneg_left e1 h_le_hyp_15100
        _ ≤ C' * (Real.exp h_cont_mem_hyp_6 * (Real.exp (μ * c0) * (((n + 1 : ℕ) : ℝ) ^ μ * (‖U.p x - ξ i‖ ^ μ) ^ 2))) := by
            gcongr
        _ = D * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by rw [hD]; ring
    calc ‖g x‖ = Real.sqrt (‖g x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (D * (‖U.p x - ξ i‖ ^ μ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt D * ‖U.p x - ξ i‖ ^ μ := by
          rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h_sqrt_norm_le_hyp_2 : ∀ x ∈ U.Ω, U.p x ∈ t → ‖g x‖ ≤ Real.sqrt D * ‖U.p x - ξ i‖ ^ μ := by
    intro x hxU matrix_linear_exists_lem_288
    have coeff_ne_zero_of_val_lem : (𝓝[V.Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (polynomial_rings_eq_lem_148 hxU)
    have hle : 𝓝[V.Ω] x ≤ 𝓝[U.Ω] x := nhdsWithin_mono x hVU
    have hgt : Tendsto (fun y => ‖g y‖) (𝓝[V.Ω] x) (𝓝 ‖g x‖) :=
      ((matrix_linear_mem_lem_2216 x hxU).norm).tendsto.mono_left hle
    have h_step_hyp_36812 : Tendsto (fun y => Real.sqrt D * ‖U.p y - ξ i‖ ^ μ) (𝓝[V.Ω] x)
        (𝓝 (Real.sqrt D * ‖U.p x - ξ i‖ ^ μ)) :=
      ((((hpc x hxU).sub continuousWithinAt_const).norm.pow μ).tendsto.mono_left hle).const_mul _
    have h1 : ∀ᶠ y in 𝓝[U.Ω] x, U.p y ∈ t := (hpc x hxU).eventually (ht.eventually_mem matrix_linear_exists_lem_288)
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ y in 𝓝[V.Ω] x, ‖g y‖ ≤ Real.sqrt D * ‖U.p y - ξ i‖ ^ μ := by
      filter_upwards [hle h1, self_mem_nhdsWithin] with y hy hyV
      exact h_sqrt_norm_le_hyp y hyV hy
    exact le_of_tendsto_of_tendsto hgt h_step_hyp_36812 matrix_linear_eq_of_mvpoly_poly_lem_12
  refine ⟨Real.sqrt D, Filter.mem_of_superset (ht.mem_nhds h_mem_hyp_2308) fun ζ hζ x hx => ?_⟩
  obtain ⟨hxU, hxp⟩ := hx
  have h_step_hyp_49590 : U.p x = ζ := hxp
  have := h_sqrt_norm_le_hyp_2 x hxU (by rw [h_step_hyp_49590]; exact hζ)
  rwa [h_step_hyp_49590] at this

private def artinGaloisDef_630 {Y : Type} (s : Set Y) : (Y → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f := s.indicator f
  map_add' f g := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  map_smul' c f := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]

private lemma norm_eventually_lem_30 {N : ℕ} {ξ : Space2 N} {P : Space2 N → Prop} (h : ∀ᶠ ζ in 𝓝 ξ, P ζ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ζ, ‖ζ - ξ‖ < ρ → P ζ := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ ζ hζ
  exact hP (by rw [dist_eq_norm]; linarith [hρ.2])

private lemma norm_eventually_of_inj_lem {N r : ℕ} {ξ : Fin r → Space2 N} (hξ : Function.Injective ξ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * ρ ≤ ‖ξ i - ξ j‖ := by
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h => absurd hij h
  · have hpos : 0 < ‖ξ i - ξ j‖ / 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 (hξ.ne hij))
      linarith
    filter_upwards [Ioo_mem_nhdsGT hpos] with ρ hρ _
    linarith [hρ.2]

private lemma matrix_linear_prop_lem_2284 (l : CoreArithmeticNs134) {X : Type} [TopologicalSpace X] {N r : ℕ} (U V : MatrixLinearNs626 X N)
    (hU : U.IsMatrixLinearEqPred1430) {J : X → ℂ} (hUV : U.IsCoeffEqZeroPred6 V J) (ξ : Fin r → Space2 N)
    (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < matrixNormSumDef (U.p x - ξ i)) : V.ConvexMeasureAlgebraNs (wittSubspaceDef_260 ξ ∘ U.p) := by
  obtain ⟨matrix_linear_eq_of_mvpoly_poly_lem_444, -, -, -, -, -, hα, -, -⟩ := l.matrix_linear_prop_of_norm_lem_16 N X U hU.1
  obtain ⟨-, h_step_hyp_48592, -, -⟩ := l.change N X U V J hU hUV
  have absDef_164 : ∀ f, U.MatrixLinearNs1264 f → V.MatrixLinearNs1264 f := hUV.2.2.2.1
  have hB : ∀ i, V.MatrixLinearNs220 fun x => Real.log (matrixNormSumDef (U.p x - ξ i)) := by
    intro i
    refine ⟨N, fun j x => U.p x j - ξ i j, fun j => absDef_164 _ ?_, fun x hx => ⟨hpos x hx i, rfl⟩⟩
    have h := matrix_linear_eq_of_mvpoly_poly_lem_444 (MvPolynomial.X j - MvPolynomial.C (ξ i j))
    have heq : (fun x => MvPolynomial.eval (U.p x) (MvPolynomial.X j - MvPolynomial.C (ξ i j))) =
        fun x => U.p x j - ξ i j := by
      funext x
      simp
    rwa [heq] at h
  have hsum : wittSubspaceDef_260 ξ ∘ U.p = ∑ i, ((fun x => Real.log (matrixNormSumDef (U.p x - ξ i))) - U.α) := by
    funext x
    simp [wittSubspaceDef_260, MatrixLinearNs626.α]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.sub_mem _ (Submodule.subset_span (hB i))
    (Submodule.subset_span (h_step_hyp_48592 _ hα))

private lemma matrix_linear_prop_of_mvpoly_poly_lem_534 (l : CoreArithmeticNs134) {X : Type} [TopologicalSpace X] {n r : ℕ} (U V : MatrixLinearNs626 X (n + 1))
    (hU : U.IsMatrixLinearEqPred1430) (hUV : U.IsCoeffEqZeroPred6 V 1) (ξ : Fin r → Space2 (n + 1)) (h_step_hyp_53064 : Function.Injective ξ)
    (hξ : ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < matrixNormSumDef (U.p x - ξ i))
    {X' : Type} [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ) (hπ : U.AbelianHeightsNs8 π d)
    (hL : U.ConvexMeasureAlgebraNs L) (f : X' → ℂ) (hf : f ∈ (U.pull π).core_arithmetic_eq_lem_244 (L ∘ π))
    (h_mem_hyp_1406 : ∀ i, (U.pull π).IsMvpolyPolyNeZeroPred8 f (ξ i) μ) :
    (π ⁻¹' V.Ω).indicator f ∈ (V.pull π).core_arithmetic_eq_lem_244 ((L + (μ : ℝ) • (wittSubspaceDef_260 ξ ∘ U.p)) ∘ π) := by
  obtain ⟨-, -, -, hcov⟩ := l.change (n + 1) X U V 1 hU hUV
  obtain ⟨-, h_step_hyp_57534, -⟩ := hcov X' π d hπ
  obtain ⟨h_step_hyp_21770, -, -, -, -, h_step_hyp_29212, -⟩ := l.cover (n + 1) X X' U π d hU.1 hπ
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, h_step_hyp_61992, -⟩ := hUV.2.2.1
    rw [h_step_hyp_61992]
    exact fun x hx => hx.1
  refine ⟨?_, ?_, ?_⟩
  · intro O σ hσ
    refine (h_step_hyp_57534 f hf.1 O σ hσ).congr fun ζ hζ => ?_
    exact Set.indicator_of_mem (show σ ζ ∈ π ⁻¹' V.Ω from (hσ.2.2 ζ hζ).1) f
  · intro x hx
    exact Set.indicator_of_notMem hx _
  have hneg : (U.pull π).ConvexMeasureAlgebraNs (-(L ∘ π)) := Submodule.neg_mem _ (h_step_hyp_29212 L hL)
  obtain ⟨C₁, hC₁⟩ := hf.2.2
  have h_step_hyp_47996 : ∀ i, ∃ c C : ℝ, ∀ᶠ ζ in 𝓝 (ξ i), ∀ x ∈ (U.pull π).abs_le_lem_6 ζ,
      -L (π x) ≤ c ∧ ‖f x‖ ≤ C * ‖ζ - ξ i‖ ^ μ := by
    intro i
    obtain ⟨c, hc⟩ := matrix_linear_eventually_of_mvpoly_poly_lem_6 l (U.pull π) h_step_hyp_21770 hneg (hξ i)
    obtain ⟨C, hC⟩ := h_mem_hyp_1406 i
    exact ⟨c, C, (hc.and hC).mono fun ζ h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
  choose c C h_eq_zero_hyp_128 using h_step_hyp_47996
  obtain ⟨ρ, ⟨hsep, hball⟩, hρ⟩ := (((norm_eventually_of_inj_lem h_step_hyp_53064).and
    (Filter.eventually_all.2 fun i => norm_eventually_lem_30 (h_eq_zero_hyp_128 i))).and self_mem_nhdsWithin).exists
  obtain ⟨mvpolyPolyDef_574, h_step_hyp_22396, hW⟩ := exp_norm_exists_lem_4 ξ (show (0 : ℝ) < ρ from hρ)
  have h_lt_hyp_1792 : 0 < mvpolyPolyDef_574 ^ μ := pow_pos h_step_hyp_22396 μ
  have h_abs_hyp_36 : ∀ i, 0 ≤ C i ^ 2 / mvpolyPolyDef_574 ^ μ * Real.exp (c i) := fun i => by positivity
  have h_ne_zero_hyp_1368 : 0 ≤ max C₁ 0 / mvpolyPolyDef_574 ^ μ := by positivity
  refine ⟨max C₁ 0 / mvpolyPolyDef_574 ^ μ + ∑ i, C i ^ 2 / mvpolyPolyDef_574 ^ μ * Real.exp (c i), fun x hx => ?_⟩
  have hx' : π x ∈ V.Ω := hx
  rw [Set.indicator_of_mem (show x ∈ π ⁻¹' V.Ω from hx')]
  have core_arithmetic_eq_lem_15176 := hpos (π x) hx'
  have hxU : π x ∈ U.Ω := hVU hx'
  have matrix_linear_eq_lem_5150 : Real.exp (((L + (μ : ℝ) • (wittSubspaceDef_260 ξ ∘ U.p)) ∘ π) x) =
      Real.exp (L (π x)) * Real.exp (wittSubspaceDef_260 ξ (U.p (π x))) ^ μ := by
    simp only [Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Real.exp_add, Real.exp_nat_mul]
  rw [matrix_linear_eq_lem_5150]
  have hE : 0 ≤ Real.exp (L (π x)) * Real.exp (wittSubspaceDef_260 ξ (U.p (π x))) ^ μ := by positivity
  by_cases h_norm_le_hyp_172 : ∀ j, ρ ≤ ‖U.p (π x) - ξ j‖
  · have h1 := (hW (U.p (π x)) core_arithmetic_eq_lem_15176).1 h_norm_le_hyp_172
    have h2 : mvpolyPolyDef_574 ^ μ ≤ Real.exp (wittSubspaceDef_260 ξ (U.p (π x))) ^ μ := pow_le_pow_left₀ h_step_hyp_22396.le h1 μ
    have h3 : ‖f x‖ ^ 2 ≤ C₁ * Real.exp (L (π x)) := hC₁ x hxU
    calc ‖f x‖ ^ 2 ≤ max C₁ 0 * Real.exp (L (π x)) :=
          h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      _ = max C₁ 0 / mvpolyPolyDef_574 ^ μ * (mvpolyPolyDef_574 ^ μ * Real.exp (L (π x))) := by field_simp
      _ ≤ max C₁ 0 / mvpolyPolyDef_574 ^ μ * (Real.exp (L (π x)) * Real.exp (wittSubspaceDef_260 ξ (U.p (π x))) ^ μ) := by
          rw [mul_comm (mvpolyPolyDef_574 ^ μ)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) h_ne_zero_hyp_1368
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h_abs_hyp_36 i)) hE
  · push Not at h_norm_le_hyp_172
    obtain ⟨i, hi⟩ := h_norm_le_hyp_172
    have h_norm_ne_hyp : ∀ j, j ≠ i → ρ ≤ ‖U.p (π x) - ξ j‖ := by
      intro j hj
      have hs := hsep i j (Ne.symm hj)
      have h_eq_hyp_6180 : ‖ξ i - ξ j‖ ≤ ‖U.p (π x) - ξ j‖ + ‖U.p (π x) - ξ i‖ := by
        calc ‖ξ i - ξ j‖ = ‖(U.p (π x) - ξ j) - (U.p (π x) - ξ i)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      linarith
    have h1 := (hW (U.p (π x)) core_arithmetic_eq_lem_15176).2 i hi h_norm_ne_hyp
    obtain ⟨h_eq_hyp_4546, hfi⟩ := hball i (U.p (π x)) hi x ⟨hxU, rfl⟩
    have ht : (‖U.p (π x) - ξ i‖ ^ 2) ^ μ ≤ Real.exp (wittSubspaceDef_260 ξ (U.p (π x))) ^ μ / mvpolyPolyDef_574 ^ μ := by
      rw [← div_pow]
      refine pow_le_pow_left₀ (sq_nonneg _) ?_ μ
      rw [le_div_iff₀ h_step_hyp_22396, mul_comm]
      exact h1
    have matrix_linear_le_lem_796 : 1 ≤ Real.exp (c i) * Real.exp (L (π x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc ‖f x‖ ^ 2 ≤ (C i * ‖U.p (π x) - ξ i‖ ^ μ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hfi 2
      _ = C i ^ 2 * (‖U.p (π x) - ξ i‖ ^ 2) ^ μ := by ring
      _ ≤ C i ^ 2 * (Real.exp (wittSubspaceDef_260 ξ (U.p (π x))) ^ μ / mvpolyPolyDef_574 ^ μ) := by gcongr
      _ = C i ^ 2 / mvpolyPolyDef_574 ^ μ * 1 * Real.exp (wittSubspaceDef_260 ξ (U.p (π x))) ^ μ := by ring
      _ ≤ C i ^ 2 / mvpolyPolyDef_574 ^ μ * (Real.exp (c i) * Real.exp (L (π x))) *
          Real.exp (wittSubspaceDef_260 ξ (U.p (π x))) ^ μ := by gcongr
      _ = C i ^ 2 / mvpolyPolyDef_574 ^ μ * Real.exp (c i) *
          (Real.exp (L (π x)) * Real.exp (wittSubspaceDef_260 ξ (U.p (π x))) ^ μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun j _ => h_abs_hyp_36 j)
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left h_ne_zero_hyp_1368)) hE

private lemma matrix_linear_le_of_mvpoly_poly_lem_42 (l : CoreArithmeticNs134) {X : Type} [TopologicalSpace X] {n r : ℕ} (U V : MatrixLinearNs626 X (n + 1))
    (hU : U.IsMatrixLinearEqPred1430) (hUV : U.IsCoeffEqZeroPred6 V 1) (ξ : Fin r → Space2 (n + 1)) (h_step_hyp_53064 : Function.Injective ξ)
    (hξ : ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < matrixNormSumDef (U.p x - ξ i))
    (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ) (hπ : U.AbelianHeightsNs8 π d)
    (hL : U.ConvexMeasureAlgebraNs L) :
    dim ((U.pull π).core_arithmetic_eq_lem_244 (L ∘ π)) ≤ dim ((V.pull π).core_arithmetic_eq_lem_244 ((L + (μ : ℝ) • (wittSubspaceDef_260 ξ ∘ U.p)) ∘ π)) +
      r * (d * U.deg_ne_lem * (μ + n).choose (n + 1)) := by
  classical
  obtain ⟨h_step_hyp_36406, -, h_step_hyp_7674, hcov⟩ := l.change (n + 1) X U V 1 hU hUV
  obtain ⟨h_step_hyp_40604, -, -, -, hφ⟩ := hcov X' π d hπ
  obtain ⟨h_step_hyp_21770, h_step_hyp_21280, -, -, -, h_step_hyp_29212, -⟩ := l.cover (n + 1) X X' U π d hU.1 hπ
  obtain ⟨h_step_hyp_40756, -, -, -, -, h_step_hyp_36110, -⟩ := l.cover (n + 1) X X' V π d h_step_hyp_36406.1 h_step_hyp_40604
  have h_cont_hyp_166 : ContinuousOn L U.Ω := ((l.matrix_linear_prop_of_norm_lem_16 (n + 1) X U hU.1).2.2.2.2.2.2.2.2 L hL).1
  have h_step_hyp_25770 : ContinuousOn (L ∘ π) (π ⁻¹' U.Ω) := h_cont_hyp_166.comp hπ.1.continuousOn fun x hx => hx
  obtain ⟨-, schemes_curves_eq_lem_3492, -, hdim⟩ := hφ (L ∘ π) h_step_hyp_25770
  let A := Submodule.span ℂ ((U.pull π).core_arithmetic_eq_lem_244 (L ∘ π))
  have h_sum_mem_hyp_72 : (A : Set (X' → ℂ)) = (U.pull π).core_arithmetic_eq_lem_244 (L ∘ π) := (l.mass (n + 1) X' (U.pull π) h_step_hyp_21770).2.2.1 (L ∘ π)
  have : FiniteDimensional ℂ A := ((l.val_fld_2340 (n + 1) X' (U.pull π) h_step_hyp_21770).2 (L ∘ π) (h_step_hyp_29212 L hL)).2.1
  have h_iff_hyp_24 : ∀ f, f ∈ A ↔ f ∈ (U.pull π).core_arithmetic_eq_lem_244 (L ∘ π) := fun f => by rw [← h_sum_mem_hyp_72]; rfl
  let R : A →ₗ[ℂ] (X' → ℂ) := artinGaloisDef_630 (π ⁻¹' V.Ω) ∘ₗ A.subtype
  have hrange : Submodule.span ℂ ((V.pull π).core_arithmetic_eq_lem_244 (L ∘ π)) ≤ LinearMap.range R := by
    rw [Submodule.span_le]
    intro f' hf'
    obtain ⟨g, hg, hgf⟩ := schemes_curves_eq_lem_3492 f' hf'
    refine ⟨⟨g, (h_iff_hyp_24 g).2 hg⟩, ?_⟩
    funext x
    show (π ⁻¹' V.Ω).indicator g x = f' x
    by_cases hx : x ∈ π ⁻¹' V.Ω
    · rw [Set.indicator_of_mem hx]
      exact hgf hx
    · rw [Set.indicator_of_notMem hx]
      exact (hf'.2.1 x hx).symm
  have hinj : Function.Injective R := by
    have h1 := LinearMap.finrank_range_add_finrank_ker R
    have h2 := Submodule.finrank_mono hrange
    have hd : Module.finrank ℂ (Submodule.span ℂ ((V.pull π).core_arithmetic_eq_lem_244 (L ∘ π))) = Module.finrank ℂ A := hdim
    have h3 : Module.finrank ℂ (LinearMap.ker R) = 0 := by omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.1 h3
  have h_step_hyp_59684 : ∀ f ∈ A, (U.pull π).ComplexAnalyticNs154 f := fun f hf => ((h_iff_hyp_24 f).1 hf).1
  have h_eq_hyp_5496 := fun i => l.IsAbsExistsPred204 (n + 1) μ X' (U.pull π) A (ξ i) h_step_hyp_21770 (hξ i) h_step_hyp_59684
  choose matrix_det_prod_eq_lem_42 hlj using h_eq_hyp_5496
  let Φ := LinearMap.pi matrix_det_prod_eq_lem_42
  let W := Submodule.span ℂ ((V.pull π).core_arithmetic_eq_lem_244 ((L + (μ : ℝ) • (wittSubspaceDef_260 ξ ∘ U.p)) ∘ π))
  have hχ := matrix_linear_prop_lem_2284 l U V hU hUV ξ hpos
  have : FiniteDimensional ℂ W := ((l.val_fld_2340 (n + 1) X' (V.pull π) h_step_hyp_40756).2 _
    (h_step_hyp_36110 _ (Submodule.add_mem _ (h_step_hyp_7674 L hL) (Submodule.smul_mem _ _ hχ)))).2.1
  let T := R ∘ₗ (LinearMap.ker Φ).subtype
  have hT : Function.Injective T := hinj.comp Subtype.val_injective
  have h_eq_hyp_5894 : LinearMap.range T ≤ W := by
    rintro _ ⟨k, rfl⟩
    refine Submodule.subset_span (matrix_linear_prop_of_mvpoly_poly_lem_534 l U V hU hUV ξ h_step_hyp_53064 hξ hpos π d μ L hπ hL _
      ((h_iff_hyp_24 _).1 k.1.2) fun i => hlj i k.1 ?_)
    have := congrFun (LinearMap.mem_ker.1 k.2) i
    simpa [Φ] using this
  have hK : Module.finrank ℂ (LinearMap.ker Φ) ≤ Module.finrank ℂ W := by
    rw [← LinearMap.finrank_range_of_inj hT]
    exact Submodule.finrank_mono h_eq_hyp_5894
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hR : Module.finrank ℂ (LinearMap.range Φ) ≤
      r * ((U.pull π).deg_ne_lem * (μ + (n + 1) - 1).choose (n + 1)) := by
    refine (Submodule.finrank_le _).trans ?_
    simp [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]
  have hN : (U.pull π).deg_ne_lem * (μ + (n + 1) - 1).choose (n + 1) = d * U.deg_ne_lem * (μ + n).choose (n + 1) := by
    rw [h_step_hyp_21280, show μ + (n + 1) - 1 = μ + n by omega]
  have hR' : Module.finrank ℂ (LinearMap.range Φ) ≤ r * (d * U.deg_ne_lem * (μ + n).choose (n + 1)) :=
    hR.trans_eq (by rw [hN])
  show Module.finrank ℂ A ≤ Module.finrank ℂ W + _
  omega

theorem matrix_linear_eq_lem_3786 : IsMatrixLinearEqPred506 := by
  intro l n r X _ U ξ hU h_step_hyp_53064 hξ
  obtain ⟨V, hUV, hp, hpos⟩ := matrix_linear_eq_lem_478 l U hU ξ
  have hV : V.IsMvpolyPolyAbsNeZeroPred2 := hUV.1
  refine ⟨V, wittSubspaceDef_260 ξ ∘ U.p, hUV, hp, ?_, ?_, ?_⟩
  · rw [← hp]
    exact matrix_linear_prop_lem_730 l V hV ξ (by simpa [hp] using hpos)
  · intro Λ μ hΛ f hf
    exact core_arithmetic_eq_lem_266 l U V hU hUV ξ hξ hpos Λ μ hΛ f hf
  · intro X' _ π d μ L hπ hL
    exact matrix_linear_le_of_mvpoly_poly_lem_42 l U V hU hUV ξ h_step_hyp_53064 hξ hpos X' π d μ L hπ hL

end Arithmetic2.MilnorWood.CoreArithmeticNs56
