import Proofs.PolynomialRings.ArtinGaloisNs78Det12
import Proofs.ComplexAnalytic.MatrixLinearNs1644ArtinGaloisIff
import Proofs.CombinatoricsGraph.YMvpolyPolySupp
import Proofs.CoreArithmetic.PMatrixLinearLe
import Proofs.CoreArithmetic.FinitelyGeneratedOfDegreTendstoNormEventually
import Proofs.PolynomialRings.PolynomialRingsNs860SumExistsLin

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.PolynomialRingsNs2224
open Matrix Complex PureShimura MixedShimura Filter
open PureShimura.CombinatoricsGraphNs1064 (matrixMatrixDef_4 IsAbsPropPred2)
open PureShimura.CombinatoricsGraphNs1064.P (schemesCurvesDef_654 CoreArithmeticNs3660)

theorem abelian_heights_le_lem_14 {ε J F A T G g C : ℝ} {j k : ℕ} (ideal_zmod_eventually_lem : j ≠ 0) (ε0 : 0 < ε) (ConvexMeasureNs1902 : 0 ≤ J) (matrixLinearDef_936 : 0 ≤ g) (MatrixLinearNs1222 : 0 ≤ G) (h1 : ε * J ^ j ≤ F)
    (h2 : F ^ k ≤ A * T ^ j) (h3 : 1 ≤ G * (g * J ^ 2)) (h4 : 1 + G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 ≤ C) : 1 ≤ C * (T ^ 2 * g ^ k) := by
  have a := pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) h1 k).trans h2) 2
  have c : 1 ≤ G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 * (T ^ 2 * g ^ k) ^ j := by
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    calc (ε ^ k) ^ 2 ≤ (ε ^ k) ^ 2 * (G * (g * J ^ 2)) ^ (j * k) := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h3)
      _ = (G * g) ^ (j * k) * ((ε * J ^ j) ^ k) ^ 2 := by ring
      _ ≤ (G * g) ^ (j * k) * (A * T ^ j) ^ 2 := mul_le_mul_of_nonneg_left a (by positivity)
      _ = _ := by ring
  have MatrixLinearNs996 : 0 ≤ T ^ 2 * g ^ k := by positivity
  have K0 : 0 ≤ G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 := by positivity
  rcases le_total 1 (T ^ 2 * g ^ k) with n | n
  · exact one_le_mul_of_one_le_of_one_le (by linarith) n
  · exact c.trans (mul_le_mul (by linarith) (pow_le_of_le_one MatrixLinearNs996 n ideal_zmod_eventually_lem) (pow_nonneg MatrixLinearNs996 j) (by linarith))

theorem coeffSumDef_2 (x : CoreArithmeticStruct38) (IsNormLePred22 : CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.IsCoreArithmeticExistsPred302) {D : PolynomialRingsNs280} {M k b r : ℕ} {θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (M0 : 0 < M) (abelian_heights_eq_lem_2914 : 3 ∣ M) (mvpoly_poly_eq_lem_1986 : 1 ≤ b)
    (h : MatrixLinearNs826.ComplexAnalyticNs18 M k θ) : ArtinGaloisNs78.CoreArithmeticStepNs2 D θ (D.core_arithmetic_eq_of_matrix_lem_476 M) 1 k b 1 := by
  obtain ⟨⟨𝒯, poly_prop_of_coeff_lem_4, one⟩, linear_recurrence_eq_lem_476, polynomial_rings_iff_lem_218, -, full⟩ := h
  have artinGaloisDef_260 : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, PureShimura.IsMatrixLinearEqPred634 D.L D.y₀ γ := fun γ u => (((x.lv D M).1 γ).1 u).1
  have ta : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ y ∈ D.X, θ (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k • θ y := fun γ u y v => funext fun i => (polynomial_rings_iff_lem_218 i).2 γ u y v
  obtain ⟨C₀, c, matrixLinearDef_1292, -⟩ := (x.cone D).2.2.2.2
  refine ⟨⟨one_pos, linear_recurrence_eq_lem_476, (one_mem (CoreArithmeticNs3660 D)).1, fun i => (poly_prop_of_coeff_lem_4.artin_galois_prop_lem_1672 i).1⟩, fun δ u => ⟨artinGaloisDef_260 δ u, fun y v => ⟨_, ta δ u y v, by simp⟩⟩, ?_,
    fun y₁ u => ?_⟩
  · obtain ⟨𝒞, artin_galois_mem_lem_526, polynomial_rings_iff_lem_290, H⟩ := IsNormLePred22 D M M0 abelian_heights_eq_lem_2914
    obtain ⟨C, hC⟩ := ((eventually_all_finite (l := atTop) (p := fun (a : D.MatrixLinearNs1498) (C : ℝ) => ∀ y ∈ a.set,
      1 ≤ C * (‖θ y‖ ^ 2 * matrixMatrixDef_4 D y ^ k)) artin_galois_mem_lem_526).2 fun a u => by
      obtain ⟨j, f, ideal_zmod_eventually_lem, artin_galois_prop_of_ideal_lem_22, ε, ε0, l⟩ := H a u
      obtain ⟨P, p, e⟩ := full j (f ^ k) ⟨(CoreArithmeticNs3660 D).pow_mem artin_galois_prop_of_ideal_lem_22.1 k, fun γ g y v => by
        rw [Pi.pow_apply, artin_galois_prop_of_ideal_lem_22.2 γ g y v, mul_pow, ← pow_mul, mul_comm j, Pi.pow_apply]⟩
      obtain ⟨A, -, hA⟩ := MatrixLinearNs806.PolynomialRingsNs860.core_arithmetic_lt_lem_330 p
      obtain ⟨R, hR⟩ := a.matrix_linear_exists_lem_198.1.isBounded.exists_norm_le
      filter_upwards [eventually_ge_atTop (1 + (|C₀| * (1 + R) ^ c) ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2)] with C hC
      rintro y ⟨t, t0, z, m, tr⟩
      have hz := a.matrix_linear_exists_lem_198.2 m
      have abelianHeightsDef_526 := (norm_nonneg z).trans (hR z m)
      have i : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
      exact abelian_heights_le_lem_14 ideal_zmod_eventually_lem.ne' ε0 (norm_nonneg _) (matrixLinearDef_1292 y tr.1).1.le (by positivity) (l z m _ y i tr)
        (((norm_pow _ _).symm.trans (congrArg norm (e y tr.1))).trans_le (hA _)) ((matrixLinearDef_1292 z hz).2.2.2.1.trans (mul_le_mul (mul_le_mul
          (le_abs_self _) (pow_le_pow_left₀ (by positivity) (by linarith [hR z m]) c) (by positivity) (abs_nonneg _))
          (CombinatoricsGraphNs1064.Y.low x.aut a x.cone i hz tr) (matrixLinearDef_1292 z hz).1.le (by positivity))) hC).exists
    refine ⟨C, fun y v => ?_⟩
    obtain ⟨γ, g, a, u, m⟩ := polynomial_rings_iff_lem_290 y v
    have := hC a u _ m
    rw [ta γ g y v, norm_smul, norm_pow] at this
    rw [← (schemesCurvesDef_654 x.cone (artinGaloisDef_260 γ g) v).2.2, Pi.one_apply, norm_one]
    exact this.trans_eq (by ring)
  · obtain ⟨T, t, n⟩ := poly_prop_of_coeff_lem_4.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 y₁ u
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.1 (one T t)
    refine ⟨1, mvpoly_poly_eq_lem_1986, MvPolynomial.X i₀, MvPolynomial.isHomogeneous_X _ _, by simpa using n, fun m => ?_⟩
    choose C hC using fun i => AbelianHeightsNs16.MatrixLinearNs1644.matrix_linear_le_of_mvpoly_poly_lem_2 x.lv x.val_fld_2438 (AbelianHeightsNs16.abelian_heights_le_lem_14 x.lv x.cone x.matrix_linear_prop_lem_1014) M0 poly_prop_of_coeff_lem_4 t (h := (θ · i) ^ m)
      ((AbelianHeightsNs16.logSuppCoeffDef D.X ℂ).pow_mem (poly_prop_of_coeff_lem_4.artin_galois_prop_lem_1672 i).2 m) (w := k * (1 + m)) (f := fun y => θ y i₀ * θ y i ^ m)
      (fun γ g y v => by simp only [ta γ g y v, Pi.smul_apply, smul_eq_mul]; ring) fun _ => by simp
    refine ⟨∑ i, |C i|, fun y v => ?_⟩
    have : Nonempty (Fin r) := ⟨i₀⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖θ y i‖
    have := hC i y v
    rw [norm_mul, norm_pow] at this
    rw [MvPolynomial.eval_X, ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi).antisymm (norm_le_pi_norm _ i), Pi.one_apply, norm_one]
    exact le_of_eq_of_le (by ring) (this.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))))
end MixedShimuraBounds.PolynomialRingsNs2224
