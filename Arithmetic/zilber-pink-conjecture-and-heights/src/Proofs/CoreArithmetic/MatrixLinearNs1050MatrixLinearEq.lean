import Proofs.MatrixLinear.MatrixLinearNs1050ZmodExists60
import Proofs.ComplexAnalytic.PolynomialRingsNs120ContInjCard
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.CombinatoricsGraph.YMvpolyPolySupp
import Proofs.CoreArithmetic.LPolyCoeffNat
import Proofs.MatrixLinear.PContEq186
import Proofs.MatrixLinear.CoreArithmeticNs3758AbsNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs1050
open PureShimura PureShimura.PolynomialRingsNs280 PureShimura.L Matrix Complex Filter Topology
open PureShimura.N.A (SchemesCurvesNs156 CoreArithmeticNs2378)
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open PureShimura.N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 artin_galois_exists_of_prod_lem ideal_eq_lem_78)
open PureShimura.N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 coreArithmeticDef_1116 core_arithmetic_iff_lem_476 matrixLinearDef_806)
open PureShimura.CombinatoricsGraphNs1064.Y (IsCombinatoricsGraphExistsPred combinatorics_graph_eq_lem_30 polynomial_rings_eq_lem_5700 card_exists_lem_116 core_arithmetic_eq_lem_9512 core_arithmetic_eq_lem_1408 combinatorics_graph_eq_lem_2154 grw combinatorics_graph_eq_lem_4376 mvpoly_poly_supp_eq_zero_lem_18)
open scoped PureShimura.N.CoreArithmeticNs3758
variable {D : PolynomialRingsNs280} {x y e h f a b a' b' : IsPolynomialRingsEqPred490 D.n ℝ} {t : ℝ}

abbrev Q (y : IsPolynomialRingsEqPred490 D.n ℝ) := CoreArithmeticNs2378 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D y)
theorem matrix_linear_eq_lem_12938 {A : CoreArithmeticNs1920 D.n ℝ} (m : ad D.L ℝ y ^ 3 = A) (u : IsPolynomialRingsEqPred490 D.n ℝ) : ⁅y, ⁅y, ⁅y, u⁆⁆⁆ = A *ᵥ u := by
  rw [← m, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]; rfl
theorem IsConvexMeasureExistsPred2 (m : y ∈ matrix_linear_nonempty_lem_12 D.L) : ArtinGaloisNs1088 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D y) y := { artin_galois_exists_of_prod_lem m with
  mvpolyPolyDef_720 := fun u => by
    show (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ u = u + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ u
    rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
  IsCoreArithmeticLtPred24 := fun u => (matrix_linear_eq_lem_12938 m.1 u).trans (neg_mulVec _ _) }
theorem matrix_linear_le_lem_2088 (T : CoreArithmeticNs1322 e h f) : PolynomialRingsNs1402 e h f := ⟨fun u => (matrix_linear_eq_lem_12938 T.1 u).trans (zero_mulVec u), T.2.1, T.2.2.1, T.2.2.2.trans (neg_smul _ _).symm⟩
theorem witt_subspace_eq_lem_336 (m : y ∈ matrix_linear_nonempty_lem_12 D.L) (u : IsPolynomialRingsEqPred490 D.n ℝ) : Q y ⁅y, u⁆ ⁅y, u⁆ ≤ Q y u u := by
  have P := IsConvexMeasureExistsPred2 m
  have := P.complex_analytic_le_lem_20 (u + ⁅y, ⁅y, u⁆⁆)
  simp only [map_add, LinearMap.add_apply, P.core_arithmetic_exists_lem_182, P.matrix_linear_eq_lem_10102 ⁅y, ⁅y, u⁆⁆ u] at this
  linarith [P.matrix_linear_prop_lem_28 u ⁅y, u⁆, P.matrix_linear_prop_lem_28 ⁅y, u⁆ u, P.core_arithmetic_eq_lem_90 y u ⁅y, u⁆]
theorem convex_measure_eq_zero_lem_20 (m : y ∈ matrix_linear_nonempty_lem_12 D.L) (u v : IsPolynomialRingsEqPred490 D.n ℝ) : Q y (u - v) (u - v) ≤ 2 * (Q y u u + Q y v v) ∧ 2 * Q y u v ≤ Q y u u + Q y v v := by
  have a := (IsConvexMeasureExistsPred2 m).complex_analytic_le_lem_20 (u + v)
  have b := (IsConvexMeasureExistsPred2 m).complex_analytic_le_lem_20 (u - v)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, (IsConvexMeasureExistsPred2 m).matrix_linear_eq_lem_10102 v u] at a b ⊢
  constructor <;> linarith

def artinGaloisDef_132 (a b : IsPolynomialRingsEqPred490 D.n ℝ) : IsPolynomialRingsEqPred490 D.n ℂ := mvpoly_poly_eq_lem_10 a + I • mvpoly_poly_eq_lem_10 b
theorem matrix_linear_exists_lem_896 (v : IsPolynomialRingsEqPred490 D.n ℂ) : ∃ a b, v = artinGaloisDef_132 a b := ⟨fun i => (v i).re, fun i => (v i).im, funext fun i => by simp [artinGaloisDef_132, mvpoly_poly_eq_lem_10, mul_comm I]⟩
theorem core_arithmetic_eq_lem_25098 : mvpoly_poly_eq_lem_10 a = artinGaloisDef_132 a 0 := funext fun i => by simp [artinGaloisDef_132, mvpoly_poly_eq_lem_10]
theorem matrix_inj_eq_lem_34 (k : artinGaloisDef_132 a b = artinGaloisDef_132 a' b') : a = a' ∧ b = b' :=
  ⟨funext fun i => by simpa [artinGaloisDef_132, mvpoly_poly_eq_lem_10] using congrArg re (congrFun k i), funext fun i => by simpa [artinGaloisDef_132, mvpoly_poly_eq_lem_10] using congrArg im (congrFun k i)⟩
theorem core_arithmetic_lt_lem_854 : I • artinGaloisDef_132 a b = artinGaloisDef_132 (-b) a := funext fun i => by apply Complex.ext <;> simp [artinGaloisDef_132, mvpoly_poly_eq_lem_10]
theorem core_arithmetic_eq_lem_12338 (M : CoreArithmeticNs1920 D.n ℝ) : M.map ofReal *ᵥ artinGaloisDef_132 a b = artinGaloisDef_132 (M *ᵥ a) (M *ᵥ b) := by rw [artinGaloisDef_132, mulVec_add, mulVec_smul, combinatorics_graph_eq_lem_4376, combinatorics_graph_eq_lem_4376, artinGaloisDef_132]
theorem core_arithmetic_exists_lem_870 : ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ artinGaloisDef_132 a b = artinGaloisDef_132 ⁅y, a⁆ ⁅y, b⁆ := by rw [matrix_eq_lem_400, core_arithmetic_eq_lem_12338]; rfl
theorem core_arithmetic_eq_lem_13474 : (star (artinGaloisDef_132 a b) ⬝ᵥ (D.exp_norm_exists_lem_6 y).map ofReal *ᵥ artinGaloisDef_132 a' b').re = Q y a a' + Q y b b' := by
  rw [core_arithmetic_eq_lem_12338, ideal_eq_lem_78, ideal_eq_lem_78]
  generalize D.exp_norm_exists_lem_6 y *ᵥ a' = c, D.exp_norm_exists_lem_6 y *ᵥ b' = d
  simp [dotProduct, artinGaloisDef_132, mvpoly_poly_eq_lem_10, Finset.sum_add_distrib]
theorem norm_le_lem_148 : matrixLinearDef_38 D y (mvpoly_poly_eq_lem_10 a) = Q y a a := by rw [core_arithmetic_eq_lem_25098, matrixLinearDef_38, core_arithmetic_eq_lem_13474]; simp
theorem core_arithmetic_lt_lem_602 (m : y ∈ matrix_linear_nonempty_lem_12 D.L) : D.pm y *ᵥ artinGaloisDef_132 a b = artinGaloisDef_132 ((-2⁻¹ : ℝ) • ⁅y, ⁅y, a - ⁅y, b⁆⁆⁆) ((2⁻¹ : ℝ) • ⁅y, a - ⁅y, b⁆⁆) := by
  rw [PolynomialRingsNs280.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, PolynomialRingsNs280.artinGaloisDef_152, core_arithmetic_exists_lem_870, core_arithmetic_exists_lem_870, lie_sub, lie_sub, (IsConvexMeasureExistsPred2 m).IsCoreArithmeticLtPred24]
  generalize ⁅y, ⁅y, a⁆⁆ = p, ⁅y, ⁅y, b⁆⁆ = q
  generalize ⁅y, a⁆ = r, ⁅y, b⁆ = s
  funext i
  apply Complex.ext <;> simp [artinGaloisDef_132, mvpoly_poly_eq_lem_10] <;> ring
theorem core_arithmetic_eq_lem_13512 (m : y ∈ matrix_linear_nonempty_lem_12 D.L) : matrixLinearDef_38 D y (D.pm y *ᵥ artinGaloisDef_132 a b) = Q y ⁅y, a - ⁅y, b⁆⁆ ⁅y, a - ⁅y, b⁆⁆ / 2 := by
  rw [core_arithmetic_lt_lem_602 m, matrixLinearDef_38, core_arithmetic_eq_lem_13474]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, (IsConvexMeasureExistsPred2 m).core_arithmetic_exists_lem_182]
  ring
theorem core_arithmetic_eq_lem_24912 : D.e2 ((I * t) • mvpoly_poly_eq_lem_10 e) *ᵥ artinGaloisDef_132 a b =
    artinGaloisDef_132 (a - (t ^ 2 / 2) • ⁅e, ⁅e, a⁆⁆ - t • ⁅e, b⁆) (b + t • ⁅e, a⁆ - (t ^ 2 / 2) • ⁅e, ⁅e, b⁆⁆) := by
  simp only [PolynomialRingsNs280.e2, matrix_linear_eq_zero_lem_1314, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, core_arithmetic_exists_lem_870]
  generalize ⁅e, ⁅e, a⁆⁆ = p, ⁅e, ⁅e, b⁆⁆ = q
  generalize ⁅e, a⁆ = r, ⁅e, b⁆ = s
  funext i
  apply Complex.ext <;> simp [artinGaloisDef_132, mvpoly_poly_eq_lem_10] <;> ring
theorem polynomial_rings_eq_lem_24 (m : y ∈ matrix_linear_nonempty_lem_12 D.L) (r w : IsPolynomialRingsEqPred490 D.n ℂ) : ‖star r ⬝ᵥ (D.exp_norm_exists_lem_6 y).map ofReal *ᵥ w‖ ≤ (matrixLinearDef_38 D y r + matrixLinearDef_38 D y w) / 2 := by
  obtain ⟨c, c1, k⟩ := exists_norm_eq_mul_self (star r ⬝ᵥ (D.exp_norm_exists_lem_6 y).map ofReal *ᵥ w)
  have g : matrixLinearDef_38 D y (c • w) = matrixLinearDef_38 D y w := by
    rw [matrixLinearDef_38, matrixLinearDef_38, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, star_def, conj_mul', c1]; simp
  rw [← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul] at k
  obtain ⟨a, b, rfl⟩ := matrix_linear_exists_lem_896 r
  obtain ⟨a', b', s⟩ := matrix_linear_exists_lem_896 (c • w)
  rw [← g, ← ofReal_re ‖_‖, k, s, matrixLinearDef_38, matrixLinearDef_38, core_arithmetic_eq_lem_13474, core_arithmetic_eq_lem_13474, core_arithmetic_eq_lem_13474]
  linarith [(convex_measure_eq_zero_lem_20 m a a').2, (convex_measure_eq_zero_lem_20 m b b').2]

theorem polynomial_rings_eq_lem_90 (c : ad D.L ℝ e ^ 3 = 0) (z : ℂ) : MatrixLinearNs34 D (D.e2 (z • mvpoly_poly_eq_lem_10 e)) ∧ ∀ z', D.e2 ((z + z') • mvpoly_poly_eq_lem_10 e) = D.e2 (z • mvpoly_poly_eq_lem_10 e) * D.e2 (z' • mvpoly_poly_eq_lem_10 e) := by
  have k : ad D.L ℂ (mvpoly_poly_eq_lem_10 e) ^ 3 = 0 := by
    rw [matrix_eq_lem_400]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [c, map_zero])
  refine ⟨(core_arithmetic_mem_lem_478 D).1 _ (by rw [matrix_linear_eq_zero_lem_1314, smul_pow, k, smul_zero]), fun z' => ?_⟩
  rw [add_smul, PolynomialRingsNs280.e2, matrix_linear_eq_lem_7480]
  rw [pow_three'] at k
  exact core_arithmetic_eq_lem_11994 (by simp [matrix_linear_eq_zero_lem_1314, smul_comm z]) (by simp [matrix_linear_eq_zero_lem_1314, k]) (by simp [matrix_linear_eq_zero_lem_1314, k])
def subsetLogPrice (e : IsPolynomialRingsEqPred490 D.n ℝ) (s : ℝ) : CoreArithmeticNs1920 D.n ℝ := 1 + s • ad D.L ℝ e + (s ^ 2 / 2) • (ad D.L ℝ e * ad D.L ℝ e)
theorem matrix_eq_lem_2048 (s : ℝ) : D.e2 ((s : ℂ) • mvpoly_poly_eq_lem_10 e) = (subsetLogPrice e s).map ofReal := by
  rw [PolynomialRingsNs280.e2, matrix_linear_eq_zero_lem_1314, matrix_eq_lem_400, smul_pow, pow_two (Matrix.map _ _)]
  ext i j
  simp [subsetLogPrice, mul_apply, one_apply, apply_ite]
  ring
theorem core_arithmetic_eq_lem_422 {g : CoreArithmeticNs1920 D.n ℝ} (k : MatrixLinearNs34 D (g.map ofReal)) : (∀ u v : IsPolynomialRingsEqPred490 D.n ℝ, ⁅g *ᵥ u, g *ᵥ v⁆ = g *ᵥ ⁅u, v⁆) ∧
    ∀ y u v, Q (g *ᵥ y) (g *ᵥ u) (g *ᵥ v) = Q y u v := by
  have j : MatrixLinearNs34 D g := ⟨isUnit_iff_ne_zero.2 fun z => k.1.ne_zero ((ofRealHom.map_det g).symm.trans (by rw [z, map_zero])), fun u =>
    Matrix.map_injective ofReal_injective ((Matrix.map_mul (f := ofRealHom)).trans (Eq.trans
      (by have := k.2 (mvpoly_poly_eq_lem_10 u); simp only [combinatorics_graph_eq_lem_4376, matrix_eq_lem_400] at this; exact this) (Matrix.map_mul (f := ofRealHom)).symm))⟩
  refine ⟨fun u v => (MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 j.2 u v).symm, fun y u v => ?_⟩
  rw [ideal_eq_lem_78, ideal_eq_lem_78, CombinatoricsGraphNs1064.P.matrix_linear_eq_zero_lem_1236 j, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec v,
    nonsing_inv_mul _ j.1, one_mulVec, one_mulVec]
theorem mvpoly_poly_eq_lem_4 {g : CoreArithmeticNs1920 D.n ℂ} (hx : x ∈ D.X) (k : MatrixLinearNs34 D g) (T : IsTensorLiouvilleMemPred2 D g x y) (v : IsPolynomialRingsEqPred490 D.n ℂ) : (D.pm x *ᵥ v = 0 → D.pm y *ᵥ g *ᵥ v = 0) ∧
    (D.artinGaloisDef_152 x *ᵥ v = I • v → D.artinGaloisDef_152 y *ᵥ g *ᵥ v = I • g *ᵥ v) := by
  have i := mul_nonsing_inv g k.1
  have u : CoreArithmeticNs3786 D.L (mvpoly_poly_eq_lem_10 y) (mvpoly_poly_eq_lem_10 y - g *ᵥ mvpoly_poly_eq_lem_10 x) := by have := T.2; rwa [core_arithmetic_iff_lem_1020] at this
  have ideal_norm_ideal_iff_lem := core_arithmetic_eq_lem_23454 (matrix_linear_mem_lem_2604 T.1)
  refine ⟨fun z => ?_, fun z => (core_arithmetic_iff_lem_386 (matrix_linear_mem_lem_2604 T.1)).1 ?_⟩
  · rw [core_arithmetic_eq_lem_25652, ← (convexMeasureDef_370 ideal_norm_ideal_iff_lem (u.rel ideal_norm_ideal_iff_lem)).1, MatrixLinearNs2814.IsPolyCoeffNatDegNeZeroPred k.2 i, core_arithmetic_eq_lem_15668 (mul_eq_one_comm.1 i), ← core_arithmetic_eq_lem_25652 D x, ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec v, mul_eq_one_comm.1 i, one_mulVec, ← mulVec_mulVec, z, mulVec_zero, mulVec_zero]
  · rw [← core_arithmetic_iff_lem_386 (matrix_linear_mem_lem_2604 hx)] at z
    rw [core_arithmetic_iff_lem_1020] at z ⊢
    exact (u.statement_type_bridge ideal_norm_ideal_iff_lem (MatrixLinearNs2814.IsCoreArithmeticLtPred24 k.2 i (core_arithmetic_eq_lem_23454 (matrix_linear_mem_lem_2604 hx))) _).2 (MatrixLinearNs2814.up k.2 i z)

theorem matrix_eq_lem_1370 {F : ℂ → ℂ} {A M : ℝ} {e : ℕ} (d : ∀ ζ : ℂ, 0 ≤ ζ.im → DifferentiableAt ℂ F ζ)
    (g : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖F ζ‖ ≤ A * (1 + ‖ζ‖) ^ e) (b : ∀ s : ℝ, ‖F s‖ ≤ M) : ‖F I‖ ≤ M := by
  have q : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im → 0 ≤ ((2⁻¹ : ℝ) * (w * w)).im := fun w a b => by
    rw [im_ofReal_mul, mul_im]; nlinarith [mul_nonneg a b]
  have := PhragmenLindelof.quadrant_I (f := fun w => F ((2⁻¹ : ℝ) * (w * w))) (C := M) (z := 1 + I)
    (DifferentiableOn.diffContOnCl fun w m => by
      rw [closure_reProdIm, closure_Ioi] at m
      exact ((d _ (q w m.1 m.2)).comp w (f := fun w : ℂ => (2⁻¹ : ℝ) * (w * w)) (by fun_prop)).differentiableWithinAt)
    ⟨1, one_lt_two, e, Asymptotics.IsBigO.of_bound |A| (eventually_inf_principal.2 (.of_forall fun w m => by
      rw [Real.rpow_one, Real.exp_nat_mul, Real.norm_of_nonneg (by positivity)]
      refine (g _ (q w (le_of_lt m.1) (le_of_lt m.2))).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) ?_ e)
        (by positivity) (abs_nonneg A))
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [Real.quadratic_le_exp_of_nonneg (norm_nonneg w), norm_nonneg w]))⟩
    (fun s _ => by simpa only [ofReal_mul] using b (2⁻¹ * (s * s)))
    (fun s _ => by
      rw [show ((2⁻¹ : ℝ) : ℂ) * (s * I * (s * I)) = (-(2⁻¹ * (s * s)) : ℝ) by push_cast; linear_combination 2⁻¹ * s * s * I_mul_I]
      exact b _) (by simp) (by simp)
  rwa [show ((2⁻¹ : ℝ) : ℂ) * ((1 + I) * (1 + I)) = I by push_cast; linear_combination 2⁻¹ * I_mul_I] at this

theorem core_arithmetic_le_lem_2092 (IsNormAbsLtPred : N.IsAbsExistsPred366) (ch : AbelianHeightsNs16.IsDiffExistsPred10) {R : ℝ} (MatrixLinearNs1918 : 0 ≤ R) (c : ad D.L ℝ e ^ 3 = 0) (p : MatrixLinearProductsNs e) (t0 : 0 ≤ t) (hx : x ∈ D.X)
    (k : ∀ y ∈ D.X, ∀ v, matrixLinearDef_38 D D.y₀ (D.pm D.y₀ *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ v) ≤ R * matrixLinearDef_38 D y (D.pm y *ᵥ v))
    (T : D.SchemesCurvesNs116 ((I * t) • mvpoly_poly_eq_lem_10 e) x D.y₀) (v : IsPolynomialRingsEqPred490 D.n ℂ) : matrixLinearDef_38 D D.y₀ (D.pm D.y₀ *ᵥ D.e2 ((I * t) • mvpoly_poly_eq_lem_10 e) *ᵥ v) ≤ R * matrixLinearDef_38 D x v := by
  generalize hr : D.pm D.y₀ *ᵥ D.e2 ((I * t) • mvpoly_poly_eq_lem_10 e) *ᵥ v = r
  have m0 : ∀ {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {z : X → ℂ}, z ∈ 𝓡 → PolynomialRingsRingNs 𝓡 fun q => D.e2 ((z q * t) • mvpoly_poly_eq_lem_10 e) := fun {_ 𝓡 _} z =>
    MatrixLinearNs2564.e2 fun i => mul_mem (mul_mem z (𝓡.algebraMap_mem t)) (𝓡.algebraMap_mem (e i))
  have m1 : ∀ {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {z : X → ℂ} {ξ : X → IsPolynomialRingsEqPred490 D.n ℂ}, z ∈ 𝓡 → MatrixLinearNs2564 𝓡 ξ → (fun q => star r ⬝ᵥ
      (D.exp_norm_exists_lem_6 D.y₀).map ofReal *ᵥ D.pm D.y₀ *ᵥ D.e2 (-ξ q) *ᵥ D.e2 ((z q * t) • mvpoly_poly_eq_lem_10 e) *ᵥ v) ∈ 𝓡 := fun z ξ =>
    matrixLinearDef_806 (MatrixLinearNs2564.const _) ((PolynomialRingsRingNs.const _).matrix_linear_eq_lem_120 ((PolynomialRingsRingNs.const _).matrix_linear_eq_lem_120 (ξ.mvpoly_poly_eq_lem_14.e2.matrix_linear_eq_lem_120 ((m0 z).matrix_linear_eq_lem_120 (MatrixLinearNs2564.const v)))))
  have o : ∀ z : ℂ, 0 ≤ z.im → IsTensorLiouvilleMemPred2 D _ x (IsCombinatoricsGraphExistsPred x (D.e2 ((z * t) • mvpoly_poly_eq_lem_10 e))) := fun z i => combinatorics_graph_eq_lem_30 (p _ (by simpa using mul_nonneg i t0) x hx)
  obtain ⟨B, hB⟩ := (ch D).2.1.exists_norm_le
  obtain ⟨C, j, -, g⟩ := m1 (𝓡 := grw (fun q : {z : ℂ // 0 ≤ z.im} => 1 + ‖q.1‖) fun q => le_add_of_nonneg_right (norm_nonneg _))
    (z := (·.1)) (ξ := fun q => D.co D.y₀ (IsCombinatoricsGraphExistsPred x (D.e2 ((q.1 * t) • mvpoly_poly_eq_lem_10 e)))) ⟨1, 1, one_pos.le, fun q => by simp⟩ fun i =>
      ⟨|B|, 0, abs_nonneg B, fun q => (norm_le_pi_norm _ i).trans ((hB _ ⟨_, (o _ q.2).1, rfl⟩).trans (by simp [le_abs_self]))⟩
  have := matrix_eq_lem_1370 (M := (matrixLinearDef_38 D D.y₀ r + R * matrixLinearDef_38 D x v) / 2) (fun z i => AnalyticAt.differentiableAt (m1 (𝓡 := coreArithmeticDef_1116 z) analyticAt_id
    (core_arithmetic_iff_lem_476.2 (polynomial_rings_eq_lem_5700 core_arithmetic_mem_lem_478 IsNormAbsLtPred hx (m0 analyticAt_id) (fun q => (polynomial_rings_eq_lem_90 c _).1) (o z i)).2.2))) (fun z i => g ⟨z, i⟩) fun s =>
      (polynomial_rings_eq_lem_24 D.mem _ _).trans (by
        have u := o s (ofReal_im s).ge
        refine div_le_div_of_nonneg_right (add_le_add_right ((k _ u.1 _).trans (mul_le_mul_of_nonneg_left ?_ MatrixLinearNs1918)) _) two_pos.le
        have w := (polynomial_rings_eq_lem_90 c (s * t)).1
        obtain ⟨a, b, rfl⟩ := matrix_linear_exists_lem_896 v
        rw [id, ← ofReal_mul, matrix_eq_lem_2048] at *
        rw [core_arithmetic_eq_lem_12338, core_arithmetic_eq_lem_13512 (matrix_linear_mem_lem_2604 u.1), combinatorics_graph_eq_lem_2154 u, (core_arithmetic_eq_lem_422 w).1, ← mulVec_sub, (core_arithmetic_eq_lem_422 w).1, (core_arithmetic_eq_lem_422 w).2, matrixLinearDef_38, core_arithmetic_eq_lem_13474, lie_sub]
        linarith [(convex_measure_eq_zero_lem_20 (matrix_linear_mem_lem_2604 hx) ⁅x, a⁆ ⁅x, ⁅x, b⁆⁆).1, witt_subspace_eq_lem_336 (matrix_linear_mem_lem_2604 hx) a, witt_subspace_eq_lem_336 (matrix_linear_mem_lem_2604 hx) b, (IsConvexMeasureExistsPred2 (matrix_linear_mem_lem_2604 hx)).core_arithmetic_exists_lem_182 b])
  rw [id, card_exists_lem_116 core_arithmetic_mem_lem_478 hx (polynomial_rings_eq_lem_90 c _).1 T, mvpoly_poly_supp_eq_zero_lem_18, neg_zero, core_arithmetic_eq_lem_1408, one_mulVec, hr] at this
  have z : matrixLinearDef_38 D D.y₀ r ≤ _ := (re_le_norm _).trans this
  linarith

theorem linear_recurrence_eq_lem_486 (IsNormAbsLtPred : N.IsAbsExistsPred366) (ch : AbelianHeightsNs16.IsDiffExistsPred10) : CoreArithmeticNs124 := fun D R e G c p t t0 x hx y T => by
  have X := matrix_linear_iff_lem_1008 T.1
  refine ⟨core_arithmetic_le_lem_2092 (D := ⟨D.n, D.L, y, matrix_linear_mem_lem_2604 T.1⟩) IsNormAbsLtPred ch R.cast_nonneg c (fun w i z m => (p w i z (X.le m)).imp fun _ k => ⟨X.ge k.1, k.2⟩) t0
    (X.ge hx) (fun z m => G.matrix_linear_exists_lem_1406 z (X.le m) y T.1) ⟨X.ge T.1, T.2⟩, ?_⟩
  rcases t0.eq_or_lt with rfl | t1
  · simp
  have o : ∀ z ∈ Metric.ball (0 : ℂ) t, IsTensorLiouvilleMemPred2 D _ y (IsCombinatoricsGraphExistsPred y (D.e2 (z • mvpoly_poly_eq_lem_10 e))) := fun z i => combinatorics_graph_eq_lem_30 ((p (z + I * t) (by
    have := (abs_le.1 (abs_im_le_norm z)).1
    rw [mem_ball_zero_iff] at i
    simp; linarith) x hx).imp fun _ k => (core_arithmetic_eq_lem_9512 core_arithmetic_mem_lem_478 hx (polynomial_rings_eq_lem_90 c _).1 T (polynomial_rings_eq_lem_90 c _).1).2 (by rwa [← (polynomial_rings_eq_lem_90 c _).2]))
  have s := G.matrix_linear_eq_lem_7046 _ 0 t (fun z i => (o z i).1) fun z i => (polynomial_rings_eq_lem_5700 core_arithmetic_mem_lem_478 IsNormAbsLtPred T.1
    (MatrixLinearNs2564.e2 fun j => mul_mem (S := Subalgebra ℂ (ℂ → ℂ)) analyticAt_id ((coreArithmeticDef_1116 z).algebraMap_mem (e j))) (fun q => (polynomial_rings_eq_lem_90 c _).1) (o z i)).2.2
  have k : ∀ s : ℝ, |s| = t / 2 → ∀ v, Q y (subsetLogPrice e s *ᵥ v) (subsetLogPrice e s *ᵥ v) ≤ 2 ^ R * Q y v v := fun r i v => by
    have m : (r : ℂ) ∈ Metric.ball (0 : ℂ) t := by simp [i, t1]
    have u := o r m
    have w := (polynomial_rings_eq_lem_90 c r).1
    have := (s r m (subsetLogPrice e r *ᵥ v)).2
    rw [matrix_eq_lem_2048] at u w this
    rwa [combinatorics_graph_eq_lem_2154 u, zero_smul, core_arithmetic_eq_lem_1408, card_exists_lem_116 core_arithmetic_mem_lem_478 T.1 N.CoreArithmeticNs322.matrix_linear_eq_zero_lem_90 (N.CoreArithmeticNs322.det_ne_zero_lem_2 T.1), ← ideal_eq_lem_78, ← ideal_eq_lem_78, (core_arithmetic_eq_lem_422 w).2, sub_zero,
      norm_real, Real.norm_eq_abs, i, sub_half, div_div_cancel₀ t1.ne'] at this
  have := finrank_le_lem_260 (artin_galois_exists_of_prod_lem (matrix_linear_mem_lem_2604 T.1)) (u := t • e) (B := 4 * 2 ^ R) fun v => by
    rw [show ⁅t • e, v⁆ = subsetLogPrice e (t / 2) *ᵥ v - subsetLogPrice e (-(t / 2)) *ᵥ v by
      rw [← sub_mulVec]; exact congrArg (· *ᵥ v) (by rw [matrix_linear_eq_zero_lem_1314, subsetLogPrice, subsetLogPrice]; module)]
    linarith [(convex_measure_eq_zero_lem_20 (matrix_linear_mem_lem_2604 T.1) (subsetLogPrice e (t / 2) *ᵥ v) (subsetLogPrice e (-(t / 2)) *ᵥ v)).1, k _ (abs_of_pos (half_pos t1)) v,
      k _ ((abs_neg _).trans (abs_of_pos (half_pos t1))) v]
  have n : D.n * (4 * 2 ^ R) ≤ A 1 R := by
    have b : 65536 ≤ R := G.matrix_linear_le_lem_2338.1
    refine le_trans ?_ ((Nat.pow_le_pow_left (show 2 * (4 * 2) ≤ R by omega) R).trans (ArtinGaloisNs2270.matrix_linear_le_lem_32 R))
    rw [mul_pow, mul_pow]
    exact Nat.mul_le_mul (G.matrix_linear_le_lem_2338.2.1.trans Nat.lt_two_pow_self.le) (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 4))
  rw [Module.finrank_fin_fun, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two, ← norm_le_lem_148] at this
  exact this.trans (by exact_mod_cast n)

theorem log_card_sum_le_lem_2 {n : ℕ} {φ : Fin n → ℝ} {B R : ℝ} (l : n ≤ R) (constantZero : 0 ≤ B) (k : ∀ i, |φ i| ≤ B) : |∑ i, φ i| ≤ R * B :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun i _ => k i).trans (by simp; gcongr))
theorem matrix_linear_le_lem_2338 {R : ℕ} (s : ConvexMeasurePermNs D.L R) (a : IsPolynomialRingsEqPred490 D.n ℝ) : (∀ b : IsPolynomialRingsEqPred490 D.n ℝ, ‖ad D.L ℝ a *ᵥ b‖ ≤ R ^ 3 * (‖a‖ * ‖b‖)) ∧
    ∀ b, |a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ b| ≤ R ^ 6 * (‖a‖ * ‖b‖) := by
  have l : (D.n : ℝ) ≤ R := by exact_mod_cast s.1
  have k : ∀ (a : IsPolynomialRingsEqPred490 D.n ℝ) i j, |ad D.L ℝ a i j| ≤ R * (‖a‖ * R) := fun a i j => by
    rw [ad, Matrix.sum_apply]
    exact log_card_sum_le_lem_2 l (by positivity) fun m => (abs_mul _ _).trans_le
      (mul_le_mul (norm_le_pi_norm a m) (by rw [map_apply]; exact_mod_cast s.2 m i j) (abs_nonneg _) (norm_nonneg _))
  refine ⟨fun b => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (log_card_sum_le_lem_2 l (by positivity) fun j => (abs_mul _ _).trans_le
    (mul_le_mul (k a i j) (norm_le_pi_norm b j) (abs_nonneg _) (by positivity))).trans_eq (by ring), fun b => ?_⟩
  rw [matrix_linear_eq_lem_12614]
  exact (log_card_sum_le_lem_2 l (by positivity) fun i => log_card_sum_le_lem_2 l (by positivity) fun j => (abs_mul _ _).trans_le
    (mul_le_mul (k a i j) (k b j i) (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem idealDef_4 : ArtinGaloisNs46 := fun D R e h f y t B s m T ne _ sum_exists_of_lin_indep_lem t0 k l w a => by
  have b : 65536 ≤ R := B
  have r : (2 : ℝ) ≤ R := by exact_mod_cast le_trans (by norm_num) b
  have mvpolyPolyDef_182 : ∀ {i j : ℕ}, i ≤ j → (R : ℝ) ^ i ≤ R ^ j := pow_le_pow_right₀ (by linarith)
  have n : 200 * (R ^ 4) ^ 10 ≤ absDef_436 4 R := by
    have i : ∀ z : ℕ, z ≤ 2 ^ z := fun _ => Nat.lt_two_pow_self.le
    calc _ ≤ R ^ 41 := by rw [← pow_mul, pow_succ' R 40]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 ^ R) ^ R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.pow_le_pow_left (i R) R)
      _ ≤ 2 ^ (2 ^ R * 2 ^ R) := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul (i R) (i R))
      _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ R := by
        rw [← pow_add, ← two_mul]
        exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ((Nat.mul_le_pow (by norm_num) R).trans (i _)))
  have o : ∀ {e : IsPolynomialRingsEqPred490 D.n ℝ}, ‖e‖ ≤ R → ∀ u : IsPolynomialRingsEqPred490 D.n ℝ, ‖ad D.L ℝ e *ᵥ u‖ ≤ R ^ 4 * ‖u‖ := fun ne u =>
    ((matrix_linear_le_lem_2338 s _).1 u).trans (by rw [pow_succ _ 3, mul_assoc]; gcongr)
  rw [norm_le_lem_148]
  refine (matrix_linear_le_lem_2464 (IsConvexMeasureExistsPred2 m) (matrix_linear_le_lem_2088 T) (normSeminorm ℝ _) (c := R ^ 4) (one_le_pow₀ (by linarith)) t0
    (fun a b => ((matrix_linear_le_lem_2338 s a).1 b).trans (mul_le_mul_of_nonneg_right (mvpolyPolyDef_182 (by norm_num)) (by positivity))) (fun a => ?_) ?_ (o ne) (o sum_exists_of_lin_indep_lem)
    (fun u z i => ?_) l a).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast n) (sq_nonneg _))
  · refine ((neg_le_abs _).trans ((matrix_linear_le_lem_2338 s a).2 a)).trans ?_
    rw [mul_pow, ← pow_mul, ← pow_two]
    exact mul_le_mul_of_nonneg_right (mvpolyPolyDef_182 (by norm_num)) (sq_nonneg _)
  · refine (finrank_le_lem_260 (artin_galois_exists_of_prod_lem m) (B := 1) fun v => (witt_subspace_eq_lem_336 m v).trans_eq (one_mul _).symm).trans ?_
    rw [Module.finrank_fin_fun, mul_one, ← pow_mul]
    exact le_trans (by exact_mod_cast s.1) (le_self_pow₀ (by linarith) (by norm_num))
  · have := k (mvpoly_poly_eq_lem_10 u)
    rw [show ‖mvpoly_poly_eq_lem_10 u‖ = ‖u‖ by simp [mvpoly_poly_eq_lem_10, Pi.norm_def], core_arithmetic_eq_lem_25098 (a := u), core_arithmetic_eq_lem_24912, core_arithmetic_eq_lem_13512 m] at this
    simp only [lie_zero, smul_zero, sub_zero, zero_add, ← i] at this
    rw [mul_pow, ← pow_mul]
    exact (show _ ≤ (2 * R : ℝ) * ‖u‖ ^ 2 by linarith).trans
      (mul_le_mul_of_nonneg_right (le_trans (by nlinarith) (mvpolyPolyDef_182 (i := 2) (by norm_num))) (sq_nonneg _))

theorem abelian_heights_le_lem_94 (linear_recurrence_eq_lem_486 : CoreArithmeticNs124) (g : IsAbsExistsPred346) (T : CoreArithmeticNs1322 e h f) (p : MatrixLinearProductsNs e) (hx : x ∈ D.X) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ y,
    D.SchemesCurvesNs116 ((I * t) • mvpoly_poly_eq_lem_10 e) x y → ∀ l w, IsComplexAnalyticEqPred180 h l w → Q y w w * (1 + t) ^ l ≤ C * ‖w‖ ^ 2 := by
  obtain ⟨_, g⟩ := g D
  obtain ⟨R₀, G₀, -⟩ := g.exists
  have u := fun z : ℝ => tendsto_natCast_atTop_atTop.eventually_ge_atTop z
  obtain ⟨R, ⟨G, -⟩, i, j, k, l⟩ := (g.and ((u ‖e‖).and ((u ‖h‖).and ((u ‖f‖).and (u (R₀ * ∑ i, ∑ j, |D.exp_norm_exists_lem_6 x i j|)))))).exists
  refine ⟨_, Nat.cast_nonneg _, fun t t0 y z m w a => norm_le_lem_148 (y := y) ▸ idealDef_4 D R e h f y t G.matrix_linear_le_lem_2338.1 G.matrix_linear_le_lem_2338.2 (matrix_linear_mem_lem_2604 z.1) T i j k t0 (fun v =>
    ((linear_recurrence_eq_lem_486 D R₀ e G₀ T.1 p t t0 x hx y z).1 v).trans (le_trans ?_ (mul_le_mul_of_nonneg_right l (sq_nonneg _)))) m w a⟩
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((re_le_norm _).trans (norm_sum_le_of_le _ fun i _ => ?_)) R₀.cast_nonneg
  rw [norm_mul, pow_two, mul_left_comm, Finset.sum_mul]
  exact mul_le_mul (by simpa using norm_le_pi_norm v i) ((norm_sum_le Finset.univ fun j => (D.exp_norm_exists_lem_6 x i j : ℂ) * v j).trans (Finset.sum_le_sum fun j _ => by
    simpa using mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _))) (norm_nonneg _) (norm_nonneg _)

theorem log_height_finrank_le_lem (linear_recurrence_eq_lem_486 : CoreArithmeticNs124) (g : IsAbsExistsPred346) : MatrixLinearNs1216 := fun D e h f T p x hx => by
  obtain ⟨C, C0, o⟩ := abelian_heights_le_lem_94 linear_recurrence_eq_lem_486 g T p hx
  have abelianHeightsDef_260 : ∀ {u}, IsComplexAnalyticEqPred180 h 1 u ↔ ⁅h, u⁆ = (1 : ℝ) • u := by simp only [IsComplexAnalyticEqPred180, Int.cast_one]; rfl
  have complexAnalyticDef_38 : ∀ {u}, IsComplexAnalyticEqPred180 h 2 u ↔ ⁅h, u⁆ = (2 : ℝ) • u := by simp only [IsComplexAnalyticEqPred180, Int.cast_ofNat]; rfl
  have T' := matrix_linear_le_lem_2088 T
  obtain ⟨u, v, c, u1, v1, c1, k⟩ := (IsConvexMeasureExistsPred2 (matrix_linear_mem_lem_2604 hx)).star T' fun a m w i j n ε ε0 => by
    have t0 : 0 ≤ C * ‖w‖ ^ 2 / ε := by positivity
    obtain ⟨y, z⟩ := p (I * (C * ‖w‖ ^ 2 / ε : ℝ)) (by rwa [I_mul_im, ofReal_re]) x hx
    have b := o _ t0 y z 1 w (abelianHeightsDef_260.2 n)
    have d := (mvpoly_poly_eq_lem_4 hx (polynomial_rings_eq_lem_90 T.1 _).1 z (artinGaloisDef_132 a m)).2 (by rw [PolynomialRingsNs280.artinGaloisDef_152, core_arithmetic_exists_lem_870, core_arithmetic_lt_lem_854, i, j])
    rw [core_arithmetic_eq_lem_24912, PolynomialRingsNs280.artinGaloisDef_152, core_arithmetic_exists_lem_870, core_arithmetic_lt_lem_854] at d
    refine ⟨C * ‖w‖ ^ 2 / ε, _, artin_galois_exists_of_prod_lem (matrix_linear_mem_lem_2604 z.1), le_of_mul_le_mul_right (a := 1 + C * ‖w‖ ^ 2 / ε) ?_ (by linarith), ?_⟩
    · rw [zpow_one] at b
      rw [mul_add ε, mul_div_cancel₀ _ ε0.ne']
      linarith
    · rw [(IsConvexMeasureExistsPred2 (matrix_linear_mem_lem_2604 z.1)).mvpolyPolyDef_720, (matrix_inj_eq_lem_34 d).2, (matrix_inj_eq_lem_34 d).1]; module
  refine ⟨u, v, abelianHeightsDef_260.2 u1, complexAnalyticDef_38.2 v1, fun z y matrix_linear_mem_lem_1776 r => ?_⟩
  rw [complexAnalyticDef_38] at matrix_linear_mem_lem_1776
  have matrix_linear_mem_lem_616 : ad D.L ℝ z ^ 3 = 0 := mvpoly_poly_coeff_eq_lem_76 fun _ q => congrArg _ (by
    obtain ⟨a, b, c, d, g, rfl, a1, mvpoly_poly_eq_lem_1986, c1, d1, g1⟩ := T'.matrix_linear_exists_lem_22 q
    have := fun {l q} (m : ⁅h, q⁆ = (l : ℝ) • q) => T'.matrix_linear_mem_of_mvpoly_poly_lem_134 matrix_linear_mem_lem_1776 (N.A.matrix_linear_eq_zero_lem_378 matrix_linear_mem_lem_1776 (N.A.matrix_linear_eq_zero_lem_378 matrix_linear_mem_lem_1776 m))
    simp [← matrix_linear_eq_lem_12938 rfl, this a1 (by norm_num), this mvpoly_poly_eq_lem_1986 (by norm_num), this c1 (by norm_num), this d1 (by norm_num), this g1 (by norm_num)])
  have d := (mvpoly_poly_eq_lem_4 hx (polynomial_rings_eq_lem_90 matrix_linear_mem_lem_616 I).1 r (artinGaloisDef_132 (h + u + v) c)).1 (by rw [core_arithmetic_lt_lem_602 (matrix_linear_mem_lem_2604 hx), k]; funext i; simp [artinGaloisDef_132, mvpoly_poly_eq_lem_10])
  have core_arithmetic_eq_lem_5790 : ⁅z, h + u + v⁆ = (-2 : ℝ) • z := by
    rw [lie_add, lie_add, T'.matrix_linear_mem_of_mvpoly_poly_lem_134 matrix_linear_mem_lem_1776 u1 (by norm_num), T'.matrix_linear_mem_of_mvpoly_poly_lem_134 matrix_linear_mem_lem_1776 v1 (by norm_num), ← lie_skew, matrix_linear_mem_lem_1776]; module
  rw [← mul_one I, ← ofReal_one, core_arithmetic_eq_lem_24912, core_arithmetic_lt_lem_602 (matrix_linear_mem_lem_2604 r.1), show (0 : IsPolynomialRingsEqPred490 D.n ℂ) = artinGaloisDef_132 0 0 from funext fun i => by simp [artinGaloisDef_132, mvpoly_poly_eq_lem_10]] at d
  refine (IsConvexMeasureExistsPred2 (matrix_linear_mem_lem_2604 r.1)).mvpoly_poly_eq_lem_14 T' u1 v1 (c := c + (-2 : ℝ) • z) (by rw [lie_add, lie_smul, c1, matrix_linear_mem_lem_1776]; module) ?_
  simpa only [core_arithmetic_eq_lem_5790, T'.matrix_linear_mem_of_mvpoly_poly_lem_134 matrix_linear_mem_lem_1776 c1 (by norm_num), lie_smul, lie_self, lie_zero, smul_zero, sub_zero, one_smul, smul_eq_zero, inv_eq_zero,
    two_ne_zero, false_or] using (matrix_inj_eq_lem_34 d).2

end PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs1050
