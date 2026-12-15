import Proofs.ComplexAnalytic.PolynomialRingsNs1260ComplexAnalyticMem
import Proofs.CoreArithmetic.AbCoreArithmeticEq
import Proofs.MatrixLinear.PContEq186
import Proofs.MatrixLinear.MatrixLinearNs984MatrixLinearEq
import Proofs.MatrixLinear.LMatrixLinearEqPart2
import Proofs.CoreArithmetic.LArtinGalois720
import Proofs.ComplexAnalytic.QDiffDetDeriv

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
open Matrix Complex PureShimura.PolynomialRingsNs280 PureShimura.H Filter Topology Metric
open MvPolynomial (eval)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs908 IsMvpolyPolyNormEqZeroPred polynomial_rings_eq_lem_776 matrix_linear_eventually_lem_124 ConvexMeasureNs2124 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 ConvexMeasureNs104 ArtinGaloisClosureNs IsMatrixLinearExistsPred384 CoreArithmeticNs1746 combinatorics_graph_iff_lem_272 combinatorics_graph_iff_lem_448 combinatorics_graph_iff_lem_126)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730)
open PureShimura.N (MatrixLinearNs34)
open PureShimura.L (artinGaloisDef_1108)
variable {D : PolynomialRingsNs280} {y y' y'' : IsPolynomialRingsEqPred490 D.n ℝ} {κ κ' : ℝ} {a a' : CoreArithmeticNs1920 D.n ℝ}

theorem matrix_eq_lem_36 (h : y ∈ D.X) : (D.exp_norm_exists_lem_6 y).PosDef := (L.matrix_linear_mem_lem_2604 h).2
theorem complex_analytic_le_lem_20 (h : y ∈ D.X) (x : IsPolynomialRingsEqPred490 D.n ℝ) : 0 ≤ x ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ x :=
  let ⟨_, s0, hs⟩ := ComplexAnalyticNs6.MatrixLinearNs984.norm_le_lem_262 (matrix_eq_lem_36 h); (mul_nonneg s0.le (sq_nonneg _)).trans (hs x)
theorem complex_analytic_eq_lem_126 : Eqv D 1 y y := fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩
theorem matrix_linear_le_lem_556 (h : Eqv D κ y y') : Eqv D κ y' y := fun x => (h x).symm
theorem matrix_linear_eq_lem_4676 (m : y ∈ D.X) (m' : y' ∈ D.X) (l : κ ≤ κ') (h : Eqv D κ y y') : Eqv D κ' y y' := fun x =>
  ⟨(h x).1.trans (mul_le_mul_of_nonneg_right l (complex_analytic_le_lem_20 m x)), (h x).2.trans (mul_le_mul_of_nonneg_right l (complex_analytic_le_lem_20 m' x))⟩
theorem complex_analytic_eq_lem_154 (k : 0 ≤ κ) (k' : 0 ≤ κ') (h : Eqv D κ y y') (h' : Eqv D κ' y' y'') : Eqv D (κ * κ') y y'' := fun x =>
  ⟨(h' x).1.trans ((mul_le_mul_of_nonneg_left (h x).1 k').trans_eq (by ring)),
    (h x).2.trans ((mul_le_mul_of_nonneg_left (h' x).2 k).trans_eq (by ring))⟩
theorem submodule_eq_of_matrix_lem_4 (h : MatrixLinearNs34 D a) (y x : IsPolynomialRingsEqPred490 D.n ℝ) : x ⬝ᵥ D.exp_norm_exists_lem_6 (a *ᵥ y) *ᵥ x = (a⁻¹ *ᵥ x) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ (a⁻¹ *ᵥ x) := by
  rw [CombinatoricsGraphNs1064.P.matrix_linear_eq_zero_lem_1236 h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]
theorem complex_analytic_mem_lem_154 (h : MatrixLinearNs34 D a) (e : Eqv D κ y y') : Eqv D κ (a *ᵥ y) (a *ᵥ y') := fun x => by
  rw [submodule_eq_of_matrix_lem_4 h, submodule_eq_of_matrix_lem_4 h]; exact e _
theorem complex_analytic_eq_lem_976 {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : CoreArithmeticNs1730 D (artinGaloisDef_1108 ℝ γ) :=
  have k := (((L.card_abs_eq_lem_4 D 3).1 γ).1 h).1
  ⟨⟨isUnit_det_of_right_inverse (L.matrix_linear_eq_lem_8980 γ).1, L.matrix_linear_eq_lem_11240 k⟩, fun y hy => k.2.subset ⟨y, hy, rfl⟩⟩
theorem polynomial_rings_mem_lem_578 (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) (h : y ∈ D.X) : arithmeticAction γ.1 y ∈ D.X := (complex_analytic_eq_lem_976 γ.2).2 y h
theorem complex_analytic_eq_lem_864 (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) (e : Eqv D κ y y') : Eqv D κ (arithmeticAction γ.1 y) (arithmeticAction γ.1 y') := complex_analytic_mem_lem_154 (complex_analytic_eq_lem_976 γ.2).1 e
theorem core_arithmetic_eq_lem_24950 {n : ℕ} (γ δ : matrixLinearDef_768 n) (y : IsPolynomialRingsEqPred490 n ℝ) : arithmeticAction (γ * δ) y = arithmeticAction γ (arithmeticAction δ y) :=
  (congrArg (· *ᵥ y) (L.matrix_eq_lem_940 γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem core_arithmetic_eq_lem_248 {n : ℕ} (y : IsPolynomialRingsEqPred490 n ℝ) : arithmeticAction 1 y = y := (congrArg (· *ᵥ y) L.matrix_eq_lem_1670).trans (one_mulVec y)
theorem matrix_linear_eq_lem_4446 {n : ℕ} (γ : matrixLinearDef_768 n) (y : IsPolynomialRingsEqPred490 n ℝ) : arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := by rw [← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248]
theorem mvpoly_poly_eq_lem_4 (h : y ∈ D.X) : ∃ a, CoreArithmeticNs1730 D a ∧ a *ᵥ D.y₀ = y :=
  let ⟨Y, _, _, e⟩ := (L.matrix_linear_eq_lem_10916 _ D.L D.y₀ D.mem).2.2.2.2.2.1 y h; ⟨_, L.det_mem_lem_16 D Y, e.symm⟩
theorem convex_measure_mem_lem_4 (h : MatrixLinearNs34 D a) (x : IsPolynomialRingsEqPred490 D.n ℝ) : a⁻¹ *ᵥ a *ᵥ x = x ∧ a *ᵥ a⁻¹ *ᵥ x = x := by
  rw [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ h.1, mul_nonsing_inv _ h.1, one_mulVec, and_self]

theorem norm_le_lem_688 {n : ℕ} {u v : IsPolynomialRingsEqPred490 n ℝ} {A B : ℝ} (h : ∀ i, |u i| ≤ A) (h' : ∀ i, |v i| ≤ B) : |u ⬝ᵥ v| ≤ n * (A * B) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (abs_mul _ _).trans_le
    (mul_le_mul (h i) (h' i) (abs_nonneg _) ((abs_nonneg _).trans (h i)))).trans_eq (by simp))

theorem tensorPower (K : ℝ) (k : ℕ) : ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B → K * B ^ k ≤ B ^ c := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt K (one_lt_two (α := ℝ))
  refine ⟨j + k, fun B h => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hj.le.trans (pow_le_pow_left₀ zero_le_two h j)) (by positivity)

theorem artinGaloisDef_934 (D : PolynomialRingsNs280) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a, MatrixLinearNs34 D a → ∀ y ∈ D.X, ∀ i j, |a i j| ≤ K * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖)) := by
  obtain ⟨C, h⟩ := CombinatoricsGraphNs1064.P.core_arithmetic_le_lem_104 (D := D)
  refine ⟨D.n * C ^ 2, by positivity, fun a ha y m i j => ?_⟩
  obtain ⟨b, hb, rfl⟩ := mvpoly_poly_eq_lem_4 m
  have := norm_le_lem_688 (fun k => (h (a * b) ⟨det_mul a b ▸ ha.1.mul hb.1.1, L.MatrixLinearNs2814.mul ha.2 hb.1.2⟩ i k).1) fun k => (h b hb.1 k j).2
  rw [← mulVec_mulVec] at this
  exact ((congrArg (fun M : CoreArithmeticNs1920 D.n ℝ => |M i j|) (mul_nonsing_inv_cancel_right b a hb.1.1)).symm.trans_le this).trans_eq (by ring)

theorem low (D : PolynomialRingsNs280) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ D.X, ∀ x, ‖x‖ ^ 2 ≤ K * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ x) := by
  obtain ⟨C, h⟩ := CombinatoricsGraphNs1064.P.core_arithmetic_le_lem_104 (D := D)
  obtain ⟨s, s0, hs⟩ := ComplexAnalyticNs6.MatrixLinearNs984.norm_le_lem_262 (matrix_eq_lem_36 (D := D) ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_mem_lem_1022)
  refine ⟨(D.n * C) ^ 2 / s, by positivity, fun y m x => ?_⟩
  obtain ⟨b, hb, rfl⟩ := mvpoly_poly_eq_lem_4 m
  obtain ⟨w, rfl⟩ : ∃ w, b *ᵥ w = x := ⟨_, (convex_measure_mem_lem_4 hb.1 x).2⟩
  have := pow_le_pow_left₀ (norm_nonneg (b *ᵥ w)) ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i =>
    (norm_le_lem_688 (fun k => (h b hb.1 i k).1) (norm_le_pi_norm w)).trans (le_abs_self _)) 2
  rw [submodule_eq_of_matrix_lem_4 hb.1, (convex_measure_mem_lem_4 hb.1 w).1]
  refine this.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hs w) (by positivity)))
  rw [sq_abs]
  field_simp

theorem matrix_linear_mem_lem_14 (m : y ∈ D.X) (m' : y' ∈ D.X) (h : ad D.L ℝ y *ᵥ y' = 0) : y = y' := by
  have p := L.matrix_linear_mem_lem_2604 m
  obtain ⟨b, hb, e⟩ := (L.closed_eq_lem_2 p).1.subset (L.matrix_linear_iff_lem_1008 m ▸ m')
  have e1 := (L.cont_iff_lem hb).1 e.symm
  have t : L.matrixDef_210 D.L y *ᵥ y' = y' := by
    rw [L.matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_zero, smul_zero, add_zero]
  rw [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at e1
  have e2 := congrArg (L.matrixDef_210 D.L y *ᵥ ·) e1
  simp only [mulVec_sub, mulVec_add, (L.matrix_linear_eq_lem_8440 p.1).matrix_linear_le_of_matrix_lem_2, show L.matrixDef_210 D.L y *ᵥ b = -b from hb.1, t, L.matrix_eq_lem_2460, L.matrix_linear_eq_lem_11984,
    neg_mulVec] at e2
  exact smul_right_injective _ (two_ne_zero' ℝ) (show (2 : ℝ) • y = (2 : ℝ) • y' by linear_combination (norm := module) -e1 - e2)

theorem matrix_linear_le_lem_506 : IsComplexAnalyticExistsPred14 := fun D => by
  obtain ⟨K, K0, hK⟩ := low D
  obtain ⟨K', K1, hK'⟩ := artinGaloisDef_934 D
  have linear_recurrence_eq_lem_476 := complex_analytic_le_lem_20 (D := D) ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_mem_lem_1022 D.y₀
  obtain ⟨c, hc⟩ := tensorPower (K * 4 * (D.y₀ ⬝ᵥ D.exp_norm_exists_lem_6 D.y₀ *ᵥ D.y₀)) 3
  obtain ⟨c', hc'⟩ := tensorPower (K' * 4) (c + 1)
  refine ⟨c + c', fun y m => ⟨matrix_eq_lem_36 m, fun y' m' => ⟨matrix_linear_mem_lem_14 m m', fun κ e => ⟨fun γ h => complex_analytic_eq_lem_864 ⟨γ, h⟩ e, fun B h1 h2 h3 => ?_⟩⟩⟩⟩
  have mvpoly_poly_eq_lem_1986 : 1 ≤ B := one_le_two.trans h1
  have polynomial_rings_eq_lem_4406 := one_le_pow₀ mvpoly_poly_eq_lem_1986 (n := c)
  have n1 : ‖y'‖ ≤ B ^ c := by
    obtain ⟨b, hb, rfl⟩ := mvpoly_poly_eq_lem_4 m'
    have := (e (b *ᵥ D.y₀)).2
    rw [submodule_eq_of_matrix_lem_4 hb.1, (convex_measure_mem_lem_4 hb.1 _).1] at this
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc _ ≤ _ := hK y m _
      _ ≤ K * (2 * B) ^ 2 * (B * (D.y₀ ⬝ᵥ D.exp_norm_exists_lem_6 D.y₀ *ᵥ D.y₀)) := by
        gcongr
        · exact complex_analytic_le_lem_20 m _
        · linarith
        · exact this.trans (mul_le_mul_of_nonneg_right h2 linear_recurrence_eq_lem_476)
      _ ≤ B ^ c := le_trans (le_of_eq (by ring)) (hc B h1)
      _ ≤ _ := le_self_pow₀ polynomial_rings_eq_lem_4406 two_ne_zero
  have polynomial_rings_not_lem_24 : K' * ((1 + ‖y'‖) * (1 + ‖y‖)) ≤ B ^ (c + c') :=
    calc _ ≤ K' * ((2 * B ^ c) * (2 * B)) := by gcongr <;> linarith
      _ ≤ B ^ c' := le_trans (le_of_eq (by ring)) (hc' B h1)
      _ ≤ _ := pow_le_pow_right₀ mvpoly_poly_eq_lem_1986 (Nat.le_add_left _ _)
  refine ⟨n1.trans (pow_le_pow_right₀ mvpoly_poly_eq_lem_1986 (Nat.le_add_right _ _)), fun γ h e' => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · exact (hK' _ (complex_analytic_eq_lem_976 h).1 y m i j).trans (e' ▸ polynomial_rings_not_lem_24 :)
  · have := hK' _ (complex_analytic_eq_lem_976 (inv_mem h)).1 y' m' i j
    rw [show artinGaloisDef_1108 ℝ γ⁻¹ *ᵥ y' = y from e' ▸ matrix_linear_eq_lem_4446 γ y, mul_comm (1 + ‖y‖)] at this
    exact this.trans polynomial_rings_not_lem_24

theorem norm_exists_lem_134 (D : PolynomialRingsNs280) : Nonempty (ComplexAnalyticNs6.ComplexAnalyticNs30 D) := ComplexAnalyticNs6.ComplexAnalyticNs144.ex L.matrix_linear_eq_lem_10916 L.submodule_eq_lem_448 OptimalSubvarieties.MatrixLinearNs1428.Q.diff_det_deriv_eq_lem D

theorem core_arithmetic_eq_lem_236 (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) : ∃ K : ℝ, 0 < K ∧ ∀ v η, K * ‖v - c.cd D.y₀‖ ≤ η → η ≤ 1 / 2 → Eqv D (1 + 2 * η) D.y₀ (c.pt v) := by
  obtain ⟨m, e, -⟩ := c.bij.2 _ ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_mem_lem_1022
  obtain ⟨s, s0, hs⟩ := ComplexAnalyticNs6.MatrixLinearNs984.norm_le_lem_262 (matrix_eq_lem_36 (D := D) ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_mem_lem_1022)
  have matrix_linear_eq_lem_6810 : ComplexAnalyticNs6.ComplexAnalyticNs144.ComplexAnalyticNs176 ℝ (fun v => D.exp_norm_exists_lem_6 (c.pt v)) (c.cd D.y₀) :=
    .mvpoly_poly_eq_lem_14 (.mul (.const _) (.add (.const _) (.smul (.cont_measurable_norm_eq_lem (.ad D.L (c.matrix_linear_eq_lem_6810.1 _ m))) 2)))
  obtain ⟨C, C0, h⟩ := (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 (matrix_linear_eq_lem_6810 i) : AnalyticAt ℝ
    (fun v i j => D.exp_norm_exists_lem_6 (c.pt v) i j) _).differentiableAt.isBigO_sub.exists_pos
  obtain ⟨δ, δ0, h⟩ := Metric.eventually_nhds_iff.1 h.bound
  refine ⟨D.n ^ 2 * C / s + 1 / δ, by positivity, fun v η h1 h2 x => ?_⟩
  have n := norm_nonneg (v - c.cd D.y₀)
  have n1 : 0 ≤ D.n ^ 2 * C / s * ‖v - c.cd D.y₀‖ := by positivity
  have polynomial_rings_not_lem_24 : 0 ≤ 1 / δ * ‖v - c.cd D.y₀‖ := by positivity
  rw [add_mul] at h1
  have h3 := h (y := v) (by
    rw [dist_eq_norm, ← div_lt_one δ0, div_eq_inv_mul, ← one_div]; linarith)
  rw [e] at h3
  have h4 : |x ⬝ᵥ (D.exp_norm_exists_lem_6 (c.pt v) - D.exp_norm_exists_lem_6 D.y₀) *ᵥ x| ≤ _ := norm_le_lem_688 (norm_le_pi_norm x) fun i => norm_le_lem_688
    (fun j => (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans h3)) (norm_le_pi_norm x)
  have h5 := h4.trans (le_trans (le_of_eq (by field_simp)) (mul_le_mul (show D.n ^ 2 * C / s * ‖v - c.cd D.y₀‖ ≤ η by linarith)
    (hs x) (by positivity) (by linarith)))
  rw [sub_mulVec, dotProduct_sub, abs_le] at h5
  have q0 := complex_analytic_le_lem_20 (D := D) ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_mem_lem_1022 x
  have val_fld_3528 : 0 ≤ η := by linarith
  have := mul_nonneg val_fld_3528 q0
  exact ⟨by linarith, by nlinarith [mul_nonneg this (sub_nonneg.2 h2), mul_le_mul_of_nonneg_left h5.1 val_fld_3528]⟩

theorem matrix_linear_eq_lem_192 (D : PolynomialRingsNs280) : ∃ K : ℝ, 0 < K ∧ ∀ (β : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, K * (‖t - z‖ / R) ≤ 1 / 2 →
      Eqv D (1 + 2 * (K * (‖t - z‖ / R))) (β z) (β t) := by
  obtain ⟨c⟩ := norm_exists_lem_134 D
  obtain ⟨K, K0, h⟩ := core_arithmetic_eq_lem_236 c
  obtain ⟨F, -, hF⟩ := ComplexAnalyticNs6.MatrixLinearNs984.left c
  obtain ⟨ρ, IsCoreArithmeticExistsPred468, hρ⟩ := c.op.2.2.1.subset_closedBall_lt 0 (c.cd D.y₀)
  refine ⟨K * ρ, by positivity, fun β z R m matrix_linear_eq_lem_6810 t ht l => ?_⟩
  obtain ⟨a, ha, e⟩ := mvpoly_poly_eq_lem_4 (m (mem_ball_self (pos_of_mem_ball ht)))
  have ha' := CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_916 ha
  have e' : a⁻¹ *ᵥ β z = D.y₀ := e ▸ (convex_measure_mem_lem_4 ha.1 _).1
  have d : DifferentiableOn ℂ (fun u => c.cd (a⁻¹ *ᵥ β u)) (ball z R) :=
    ((MatrixLinearNs806.Ab.abelian_heights_lt_lem_46 c L.matrix_linear_eq_lem_10916 L.submodule_eq_lem_448 ha').comp (f := fun u => F (D.co D.y₀ (β u)))
      (fun u hu => ((ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 F _).comp (matrix_linear_eq_lem_6810 u hu)).differentiableAt.differentiableWithinAt)
      fun u hu => Set.mem_of_eq_of_mem (hF _ (m hu)) (c.bij.2 _ (m hu)).1).congr fun u hu => by
        rw [Function.comp_apply, hF _ (m hu), (c.bij.2 _ (m hu)).2.1]
  have s := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := ρ) d (fun u hu => by
    beta_reduce; rw [e']; exact hρ (c.bij.2 _ (ha'.2 _ (m hu))).1) ht
  rw [e', dist_eq_norm, dist_eq_norm] at s
  have := complex_analytic_mem_lem_154 ha.1 (h _ _ ((mul_le_mul_of_nonneg_left s K0.le).trans_eq (by ring)) l)
  rwa [e, (c.bij.2 _ (ha'.2 _ (m ht))).2.1, (convex_measure_mem_lem_4 ha.1 _).2] at this

theorem complex_analytic_eq_lem_156 : complexAnalyticDef_104 := fun D => by
  obtain ⟨K, K0, h⟩ := matrix_linear_eq_lem_192 D
  obtain ⟨c, hc⟩ := exists_nat_ge (2 * K)
  refine ⟨c, fun β z R m matrix_linear_eq_lem_6810 t ht => ?_⟩
  have l : 0 < R - ‖t - z‖ := sub_pos.2 (mem_ball_iff_norm.1 ht)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K * ‖t - z‖ / (R - ‖t - z‖))
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨w, rfl⟩ : ∃ w, t = z + n * w := ⟨(t - z) / n, by
    rw [mul_div_cancel₀ _ (by exact_mod_cast n0.ne'), add_sub_cancel]⟩
  have norm_sum_eq_lem_28 : ∀ k : ℕ, ‖z + k * w - z‖ = k * ‖w‖ := fun k => by rw [add_sub_cancel_left, norm_mul, norm_natCast]
  rw [norm_sum_eq_lem_28] at l hn ⊢
  have polynomial_rings_lt_lem_158 := norm_nonneg w
  have l1 : 2 * K * ‖w‖ ≤ R - n * ‖w‖ := le_of_mul_le_mul_left (by rw [div_lt_iff₀ l] at hn; linarith) n0
  suffices ∀ k : ℕ, k ≤ n → Eqv D ((R / (R - k * ‖w‖)) ^ c) (β z) (β (z + k * w)) from this n le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, sub_zero, add_zero, div_self (pos_of_mem_ball ht).ne', one_pow]
    exact complex_analytic_eq_lem_126
  | succ k ih =>
    have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ n by exact_mod_cast hk) polynomial_rings_lt_lem_158
    have linear_recurrence_eq_lem_500 : 0 ≤ k * ‖w‖ := by positivity
    obtain ⟨r, hr⟩ : ∃ r, r = R - k * ‖w‖ := ⟨_, rfl⟩
    have r1 : 0 < r - ‖w‖ := by linarith
    have abelianHeightsDef_526 : 0 < r := by linarith
    have MatrixLinearNs1918 : 0 < R := by linarith
    have s : ball (z + k * w) r ⊆ ball z R := ball_subset_ball' (by rw [dist_eq_norm, norm_sum_eq_lem_28]; linarith)
    have b : z + k * w + w ∈ ball (z + k * w) r := by rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith
    have := h β _ r (m.mono_left s) (matrix_linear_eq_lem_6810.mono s) _ b (by
      rw [add_sub_cancel_left, ← mul_div_assoc, div_le_iff₀ abelianHeightsDef_526]; linarith)
    rw [add_sub_cancel_left] at this
    have := complex_analytic_eq_lem_154 (by positivity) (by positivity) (hr ▸ ih (Nat.le_of_succ_le hk)) (matrix_linear_eq_lem_4676 (κ' := (r / (r - ‖w‖)) ^ c)
      (m (s (mem_ball_self abelianHeightsDef_526))) (m (s b)) (by
        have p : 0 ≤ ‖w‖ / r := by positivity
        calc _ ≤ 1 + c * (‖w‖ / r) := by nlinarith
          _ ≤ _ := one_add_mul_le_pow (by linarith) c
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (by
            rw [one_add_div abelianHeightsDef_526.ne', div_le_div_iff₀ abelianHeightsDef_526 r1]; nlinarith) c) this)
    rw [← mul_pow, div_mul_div_cancel₀ abelianHeightsDef_526.ne', hr] at this
    rwa [Nat.cast_succ, Nat.cast_succ, add_one_mul, add_one_mul, ← add_assoc, ← sub_sub]

variable {g : CoreArithmeticNs1034}
theorem complex_analytic_eq_lem_954 {a : MatrixLinearNs2678 g} (ha : a.IsAnalyticLtPred) (γ : IsMultiplicativeSpectrumPoint g) : (a.matrix_linear_eq_lem_120 γ).IsAnalyticLtPred :=
  ⟨ha.1, (analytic_mem_lem_12 γ).comp ha.2.1 ha.2.2, fun _ h => complex_analytic_mem_lem_28 γ (ha.2.2 h)⟩
theorem complex_analytic_eq_lem_992 {k : ℕ} {a b : MatrixLinearNs2678 g} (h : CoreArithmeticNs908 MatrixLinearNs42 k a b) (γ : IsMultiplicativeSpectrumPoint g) : CoreArithmeticNs908 MatrixLinearNs42 k (a.matrix_linear_eq_lem_120 γ) (b.matrix_linear_eq_lem_120 γ) :=
  h.map (MatrixLinearNs2678.matrix_linear_eq_lem_120 γ) fun _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨complex_analytic_eq_lem_954 h1 γ, complex_analytic_eq_lem_954 h2 γ, h3, h4, fun _ ht => congrArg (complexAnalyticDef_36 γ) (h5 ht)⟩
theorem complex_analytic_prop_lem {a b : MatrixLinearNs2678 g} (ha : a.IsAnalyticLtPred) (hc : b.c = a.c) (hR : b.R = a.R) (h : Set.EqOn a.β b.β (ball a.c a.R)) :
    MatrixLinearNs42 a b := by
  have := ha.1
  refine ⟨ha, ⟨hR ▸ ha.1, ?_, ?_⟩, ?_, ?_, h.mono Set.inter_subset_left⟩
  · rw [hc, hR]
    exact ha.2.1.congr isOpen_ball h
  · rw [hc, hR]
    exact ha.2.2.congr h
  · rw [hc, hR, sub_self, norm_zero, min_self]
    positivity
  · rw [hc, hR, sub_self, sub_self, abs_zero, norm_zero]

theorem det_eq_lem_278 (u : complexAnalyticDef_104) (D : PolynomialRingsNs280) : ∃ c : ℕ, ∀ (g : CoreArithmeticNs1034) (R : CoreArithmeticInjNs2 D g) (a : MatrixLinearNs2678 g), a.IsAnalyticLtPred → ∀ t ∈ closedBall a.c (a.R / 2), ∀ j,
    Eqv D (2 ^ c) (R.pt j (a.β a.c)) (R.pt j (a.β t)) := (u D).imp fun c h g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact matrix_linear_eq_lem_4676 (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.matrix_linear_eq_lem_6810 j).comp ha.2.1 ha.2.2) t b)

theorem complex_analytic_eq_lem_4 : IsComplexAnalyticEqPred120 := fun u _ D => (det_eq_lem_278 u D).imp fun c h g R k a ha => by
  refine ⟨?_, fun Γ A m γ hA ⟨L, hL, h_step_hyp_36432, hγ⟩ => ?_⟩
  · induction k with
    | zero => exact fun b hb => combinatorics_graph_iff_lem_272.1 hb ▸ ⟨ha, by rw [zero_add, mul_one]; exact h g R a ha⟩
    | succ k ih =>
      intro b' hb
      obtain ⟨b, hb, h1, h2, h3, -, h5⟩ := combinatorics_graph_iff_lem_448.1 hb
      have r := h1.1
      have core_arithmetic_eq_lem_23628 : b'.c ∈ closedBall b.c (b.R / 2) := by
        rw [mem_closedBall_iff_norm, norm_sub_rev]
        linarith [min_le_left b.R b'.R]
      refine ⟨h2, fun t ht j => ?_⟩
      have := (ih b hb).2 _ core_arithmetic_eq_lem_23628 j
      rw [h5 ⟨closedBall_subset_ball (half_lt_self r) core_arithmetic_eq_lem_23628, mem_ball_self h2.1⟩] at this
      rw [Nat.mul_succ, pow_add]
      exact complex_analytic_eq_lem_154 (by positivity) (by positivity) this (h g R b' h2 t ht j)
  have key : CoreArithmeticNs908 MatrixLinearNs42 (L.length * (k + 1) + 1) a (a.matrix_linear_eq_lem_120 L.prod.1) := by
    clear hL hγ
    induction L with
    | nil =>
      rw [List.length_nil, zero_mul, zero_add]
      exact combinatorics_graph_iff_lem_126.2 (complex_analytic_prop_lem ha rfl rfl fun t _ => (complex_analytic_eq_lem_498 _).symm)
    | cons δ L ih =>
      have h3 := ((hA δ (h_step_hyp_36432 δ List.mem_cons_self)).trans (complex_analytic_eq_lem_992 (ih fun x hx => h_step_hyp_36432 x (List.mem_cons_of_mem _ hx))
        δ.1)).trans (combinatorics_graph_iff_lem_126.2 (complex_analytic_prop_lem (b := a.matrix_linear_eq_lem_120 (δ.1 * L.prod.1)) (complex_analytic_eq_lem_954 (complex_analytic_eq_lem_954 ha _) _) rfl rfl fun t ht =>
          (complex_analytic_eq_lem_246 _ _ (ha.2.2 ht)).symm))
      rw [List.prod_cons, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact key.IsWittSubspaceLtPred2 (by gcongr) (complex_analytic_prop_lem (complex_analytic_eq_lem_954 ha _) rfl rfl fun _ _ => rfl)

end PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
