import Proofs.CoreArithmetic.GWittSubspaceNs304
import Proofs.ComplexAnalytic.PolynomialRingsNs1260MatrixEq36

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.H.G
open PureShimura PureShimura.H PureShimura.MatrixLinearNs1216 Matrix PureShimuraBounds.K
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314)
variable {s : Sc} {i j n : ℕ} {D : PolynomialRingsNs280}
theorem matrix_linear_mem_of_norm_lem_8 (z : Z s D) (y : IsPolynomialRingsEqPred490 D.n ℝ) (B : ℝ) (b : 2 ≤ B) (q : ‖y‖ ≤ B) :
    AbelianHeightsNs314 (B ^ s.convex_measure_le_lem_54 7) (D.exp_norm_exists_lem_6 y) ∧ (y ∈ D.X → AbelianHeightsNs314 (B ^ s.convex_measure_le_lem_54 7) (D.exp_norm_exists_lem_6 y)⁻¹) := by
  have := z.polynomial_rings_eq_lem_2
  have a : CoreArithmeticNs2626 s (fun (y : IsPolynomialRingsEqPred490 D.n ℝ) B => ‖y‖ ≤ B) 1 3 fun y => ad D.L ℝ y := .matrix_linear_eventually_lem_2 z fun _ _ _ => Or.inr
  have t : CoreArithmeticNs2626 s (fun (y : IsPolynomialRingsEqPred490 D.n ℝ) B => ‖y‖ ≤ B) 1 6 fun y => L.matrixDef_210 D.L y := by
    simp only [L.matrixDef_210, pow_two]
    exact CoreArithmeticNs2626.mvpoly_poly_eq_lem.add ((a.core_arithmetic_mem_lem_6 a).smul 2)
  have h := ((CoreArithmeticNs2626.const z.tensorKronecker.1).core_arithmetic_mem_lem_6 t).mvpoly_poly_eq_lem_14 y B b q
  have h' := (t.core_arithmetic_mem_lem_6 (.const z.tensorKronecker.2)).mvpoly_poly_eq_lem_14 y B b q
  rw [Pi.one_apply, abs_one, mul_one] at h h'
  exact ⟨h, fun m => Ab.matrix_linear_eq_lem_5840 m ▸ h'⟩
theorem matrix_linear_le_lem_1822 {M : CoreArithmeticNs1920 n ℝ} (h : M.PosDef) (x : IsPolynomialRingsEqPred490 n ℝ) (i : Fin n) : x i ^ 2 ≤ M⁻¹ i i * (x ⬝ᵥ M *ᵥ x) := by
  have e : M *ᵥ M⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (M⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ M *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Mᵀ = M from h.1, e, single_one_dotProduct]
  rw [show M⁻¹ i i = (M⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize M⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ M *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    exact this.trans_eq (by ring)
  rw [discrim] at this
  linarith
end PureShimuraBounds.H.G

namespace PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
open Matrix Complex PureShimura.PolynomialRingsNs280 PureShimura.H Filter Topology Metric PureShimuraBounds.H PureShimuraBounds.H.G
open PureShimuraBounds.K (Sc CoreArithmeticNs1070 absDef)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs908 ConvexMeasureNs104 combinatorics_graph_iff_lem_272 combinatorics_graph_iff_lem_448 combinatorics_graph_iff_lem_126)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
open PureShimura.N (MatrixLinearNs34)
open PureShimura.L (artinGaloisDef_1108)
variable {s : Sc} {D : PolynomialRingsNs280}
theorem complex_analytic_le_lem_50 (z : Z s D) : WittSubspaceNs304 s 15 (coreArithmeticDef_678 D) := by
  have := z.polynomial_rings_eq_lem_2
  have lo : ∀ y ∈ D.X, ∀ B : ℝ, 2 ≤ B → ‖y‖ ≤ B → ∀ x i, x i ^ 2 ≤ B ^ s.convex_measure_le_lem_54 7 * (x ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ x) := fun y m B b q x i =>
    (matrix_linear_le_lem_1822 (matrix_eq_lem_36 m) x i).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((matrix_linear_mem_of_norm_lem_8 z y B b q).2 m i i)) (complex_analytic_le_lem_20 m x))
  have en : ∀ a, MatrixLinearNs34 D a → ∀ y, a *ᵥ y ∈ D.X → ∀ B : ℝ, 2 ≤ B → ‖y‖ ≤ B → ‖a *ᵥ y‖ ≤ B → ∀ i j, |a i j| ≤ B ^ s.convex_measure_le_lem_54 7 :=
    fun a h y m B b q q' i j => by
      have := lo _ m B b q' (a *ᵥ Pi.single j 1) i
      rw [submodule_eq_of_matrix_lem_4 h, (convex_measure_mem_lem_4 h _).1, mulVec_single_one, mulVec_single_one, single_one_dotProduct] at this
      exact abs_le_of_sq_le_sq (this.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((matrix_linear_mem_of_norm_lem_8 z y B b q).1 j j))
        (by positivity)).trans_eq (sq _).symm)) (by positivity)
  have linear_recurrence_eq_lem_476 := complex_analytic_le_lem_20 (D := D) ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_mem_lem_1022 D.y₀
  have sumDef_200 := fun i => (norm_le_pi_norm D.y₀ i).trans z.sumDef_200
  obtain ⟨c, _, hc⟩ := suppCoeffSumDef_2 s (D.y₀ ⬝ᵥ D.exp_norm_exists_lem_6 D.y₀ *ᵥ D.y₀) (D.n * (s.convex_measure_le_lem_54 0 * (D.n * (s.convex_measure_le_lem_54 0 ^ s.convex_measure_le_lem_54 7 * s.convex_measure_le_lem_54 0)))) (s.convex_measure_le_lem_54 7 + 1)
    (by push_cast; exact (le_abs_self _).trans (norm_le_lem_688 sumDef_200 fun i => norm_le_lem_688
      ((matrix_linear_mem_of_norm_lem_8 z _ _ (by exact_mod_cast absDef s 2 0) z.sumDef_200).1 i) sumDef_200))
  refine ⟨(c + 1) * s.convex_measure_le_lem_54 7, ⟨absDef s _ _⟩, fun y m => ⟨matrix_eq_lem_36 m, fun y' m' => ⟨matrix_linear_mem_lem_14 m m', fun κ e => ⟨fun γ h => complex_analytic_eq_lem_864 ⟨γ, h⟩ e,
    fun B h1 h2 h3 => ?_⟩⟩⟩⟩
  have mvpoly_poly_eq_lem_1986 : 1 ≤ B := one_le_two.trans h1
  have polynomial_rings_eq_lem_4406 := one_le_pow₀ mvpoly_poly_eq_lem_1986 (n := c + 1)
  have polynomial_rings_eq_lem_3516 : B ≤ B ^ (c + 1) := le_self_pow₀ mvpoly_poly_eq_lem_1986 c.succ_ne_zero
  have n1 : ‖y'‖ ≤ B ^ (c + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    obtain ⟨b, hb, rfl⟩ := mvpoly_poly_eq_lem_4 m'
    have := (e (b *ᵥ D.y₀)).2
    rw [submodule_eq_of_matrix_lem_4 hb.1, (convex_measure_mem_lem_4 hb.1 _).1] at this
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ _ := lo y m B h1 h3 _ i
      _ ≤ B ^ s.convex_measure_le_lem_54 7 * (B * (D.y₀ ⬝ᵥ D.exp_norm_exists_lem_6 D.y₀ *ᵥ D.y₀)) :=
        mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right h2 linear_recurrence_eq_lem_476)) (by positivity)
      _ ≤ B ^ c := le_trans (le_of_eq (by ring)) (hc B h1)
      _ ≤ B ^ (c + 1) := pow_le_pow_right₀ mvpoly_poly_eq_lem_1986 c.le_succ
      _ ≤ _ := le_self_pow₀ polynomial_rings_eq_lem_4406 two_ne_zero
  rw [pow_mul]
  refine ⟨n1.trans (le_self_pow₀ polynomial_rings_eq_lem_4406 (Nat.one_le_iff_ne_zero.1 (absDef s 1 7))), fun γ h e' => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · subst e'
    exact en _ (complex_analytic_eq_lem_976 h).1 y m' _ (h1.trans polynomial_rings_eq_lem_3516) (h3.trans polynomial_rings_eq_lem_3516) n1 i j
  · have r : artinGaloisDef_1108 ℝ γ⁻¹ *ᵥ y' = y := e' ▸ matrix_linear_eq_lem_4446 γ y
    exact en _ (complex_analytic_eq_lem_976 (inv_mem h)).1 y' (r.symm ▸ m) _ (h1.trans polynomial_rings_eq_lem_3516) n1 (r.symm ▸ h3.trans polynomial_rings_eq_lem_3516) i j
end PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260

namespace PureShimura.MatrixLinearNs1216.Ab
open Matrix PureShimura.L PureShimura.PolynomialRingsNs280 PureShimura.MatrixLinearNs806.MatrixLinearNs160 Filter PureShimuraBounds.H.G
open PureShimuraBounds.K (Sc CoreArithmeticNs1070 absDef)
open PureShimura.WittSubspaceNs26 (matrix_linear_eq_of_matrix_lem_974)
open MatrixLinearNs2372 (matrixMatrixDef_80)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746)
open MatrixLinearNs2372.ComplexAnalyticNs108.G (artin_galois_le_lem_50 norm_le_lem_362 artin_galois_le_lem_500 matrix_eq_lem_1328 matrix_eq_lem_958 matrix_iff_lem_2 core_arithmetic_le_lem_288 card_abs_le_of_matrix_lem_26 matrix_linear_eq_of_matrix_lem_1126 matrix_linear_lt_of_matrix_lem_10 matrix_linear_eq_of_matrix_lem_1168 matrixLinearDef_486 card_le_of_matrix_lem_12 matrix_eq_lem_2762
  matrix_eq_lem_998)
variable {s : Sc} {D : PolynomialRingsNs280}
theorem matrix_linear_exists_lem_1108 (lv : F.CanonicalHeights) (z : Z s D) : WittSubspaceNs304 s 15 (coreArithmeticDef_526 D) := by
  have := z.polynomial_rings_eq_lem_2
  obtain ⟨k, _, hk⟩ := suppCoeffSumDef_2 s (Fintype.card (Fin D.n)) _ (s.convex_measure_le_lem_54 7 * 2) le_rfl
  refine ⟨k, ⟨absDef s _ _⟩, fun U y N v o p => ⟨fun B b q => ?_, matrix_linear_iff_lem_208 p o, fun γ m => matrix_linear_eq_lem_64 (((lv D 3).1 γ).1 m).1 p⟩⟩
  refine artin_galois_le_lem_50 (matrix_iff_lem_2.1 ((card_le_of_matrix_lem_12 (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 o.1) (tensorLiouvilleDef_20 p) (matrix_linear_le_lem_512 p o) (polynomialRingsDef_1072 p o)).2 _ (matrix_linear_mem_of_norm_lem_8 z y B b q).1
    ((matrix_linear_mem_of_norm_lem_8 z y B b q).2 o.1))) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hk B b) (tensorLiouvilleDef_20 p).le))
  ring
end PureShimura.MatrixLinearNs1216.Ab
