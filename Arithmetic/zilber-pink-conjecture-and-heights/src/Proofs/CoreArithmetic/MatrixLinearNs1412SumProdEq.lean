import Proofs.ComplexAnalytic.PolynomialRingsNs120ContInjCard
import Proofs.MatrixLinear.MatrixLinearNs1412PolynomialRingsNs612
import Proofs.CoreArithmetic.LPolyCoeffNat
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.CombinatoricsGraph.TMatrixAbsLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs1412
open PureShimura PureShimura.L PureShimura.PolynomialRingsNs280 Matrix Complex Finset
open MatrixLinearNs2372 (matrixMatrixDef_80)

theorem sum_prod_eq_lem_184 : IsLinearRecurrenceIffPred8 := fun n R Q U χ χ' g l d b w w' i j => by
  have p : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) g)
  obtain ⟨C, c, H⟩ := MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_abs_le_of_card_lem_2 (κ := Fin n) MatrixLinearNs2372.core_arithmetic_eq_lem_17102 (c := 1 / R) (by positivity) (CoreArithmeticNs1418.ContainsSpecialLinear.E g 1)
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 g ((CoreArithmeticNs1418.Le.add (.coreArithmeticDef_56 l) (.coreArithmeticDef_56 l) : CoreArithmeticNs1418.Le 1 R _).mono))
    (by rw [one_div, inv_inv]; exact CoreArithmeticNs1418.core_arithmetic_le_lem_154 1 le_rfl)
  have m : ∀ A : CoreArithmeticNs1920 n ℤ, matrixMatrixDef_80 (U.det • A) = (U.det : ℝ) • matrixMatrixDef_80 A := fun A => Matrix.ext fun _ _ => Int.cast_mul _ _
  have o : matrixMatrixDef_80 (1 : CoreArithmeticNs1920 n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have t : ∀ A B : CoreArithmeticNs1920 n ℤ, matrixMatrixDef_80 A * matrixMatrixDef_80 B = matrixMatrixDef_80 (A * B) := fun A B => (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  have b' : |(U.det : ℝ)| ≤ R := by exact_mod_cast b
  have := H _ Q χ' χ (U.det • U) U.adjugate (2 * (R * R * R)) w' w (by positivity)
    (by rw [mul_assoc, t, mul_adjugate, m, m, o, transpose_mul, w.1.eq, transpose_smul, mul_smul_comm, smul_mul_assoc, mul_one]) (by
      rw [m, mul_smul_comm, t, adjugate_mul, m, o, trace_smul, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
        ← mul_assoc _ _ (n : ℝ), ← abs_mul_abs_self (U.det : ℝ)]
      gcongr) i j
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at c
  have a := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 6 R)
  have y : CoreArithmeticNs1418.E 6 R * (2 * (R * R * R)) ≤ A 1 R := (CoreArithmeticNs1418.matrix_linear_eq_lem_192 g ((CoreArithmeticNs1418.Le.coreArithmeticDef_56 le_rfl).mul (CoreArithmeticNs1418.Le.mul .abelian_heights_le_lem_14
    (((a 0).mul (a _)).mul (a _)))).mono).trans (convexMeasureDef_40 g (by unfold ContainsSpecialLinear at g; nlinarith))
  have z : |(U.det • U) i j| ≤ (CoreArithmeticNs1418.E 6 R * (2 * (R * R * R)) : ℕ) := by
    exact_mod_cast this.trans (mul_le_mul_of_nonneg_right c (by positivity))
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul] at z
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans (z.trans (Int.ofNat_le.2 y))

variable {D : PolynomialRingsNs280} {x x' y h f : IsPolynomialRingsEqPred490 D.n ℝ}
theorem norm_le_lem_148 (y w : IsPolynomialRingsEqPred490 D.n ℝ) : matrixLinearDef_38 D y (mvpoly_poly_eq_lem_10 w) = w ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ w := by
  rw [matrixLinearDef_38, ← matrix_linear_eq_of_matrix_lem_1158]; simp [mvpoly_poly_eq_lem_10, dotProduct]
theorem tensor_liouville_le_lem_258 (x : IsPolynomialRingsEqPred490 D.n ℝ) : ∃ C : ℝ, ∀ v, matrixLinearDef_38 D x v ≤ C * ‖v‖ ^ 2 := by
  refine ⟨∑ i, ∑ j, ‖(D.exp_norm_exists_lem_6 x).map ofReal i j‖, fun v => (re_le_norm _).trans ((norm_sum_le _ _).trans ?_)⟩
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul, Pi.star_apply, norm_star, sq, mul_comm, ← mul_assoc, sum_mul]
  exact mul_le_mul ((norm_sum_le _ _).trans (sum_le_sum fun j _ => (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)))) (norm_le_pi_norm v i) (norm_nonneg _) (by positivity)
theorem mvpoly_poly_eq_lem_28 (m : y ∈ matrix_linear_nonempty_lem_12 D.L) (u w : IsPolynomialRingsEqPred490 D.n ℝ) : 2 * (w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ u) ≤ u ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ u + w ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ w := by
  have p : 0 ≤ (u + matrixDef_210 D.L y *ᵥ w) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ (u + matrixDef_210 D.L y *ᵥ w) := m.2.posSemidef.dotProduct_mulVec_nonneg _
  have s : ∀ a b, a ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ b = b ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, show (D.exp_norm_exists_lem_6 y)ᵀ = D.exp_norm_exists_lem_6 y from m.2.1, dotProduct_comm]
  have e : ∀ v, D.exp_norm_exists_lem_6 y *ᵥ v = -(matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrixDef_210 D.L y *ᵥ v) := fun v => by rw [mulVec_mulVec, ← neg_mulVec]; rfl
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, s (_ *ᵥ w) u, e (_ *ᵥ w), mulVec_mulVec w, matrix_linear_eq_lem_4560 m.1, one_mulVec,
    dotProduct_neg, dotProduct_neg, matrix_linear_eq_lem_2948 u, matrix_linear_eq_lem_2948 (_ *ᵥ w)] at p
  rw [e w, dotProduct_neg]
  linarith
section
variable {ι : Type} {r : ι → IsPolynomialRingsEqPred490 D.n ℝ} {s t u : ι} (e : r u = r s + r t)
  (hr : ∀ s t u, ad D.L ℝ (r s) *ᵥ r t = 0 ∧ ad D.L ℝ (r s) * ad D.L ℝ (r t) * ad D.L ℝ (r u) = 0)
include hr e
theorem polynomial_rings_le_lem_990 {w : ℂ} (hx : x ∈ D.X) (p : D.SchemesCurvesNs116 (w • mvpoly_poly_eq_lem_10 (r t)) x x') (q : D.SchemesCurvesNs116 (w • mvpoly_poly_eq_lem_10 (r s)) x' y) : D.SchemesCurvesNs116 (w • mvpoly_poly_eq_lem_10 (r u)) x y := by
  obtain ⟨A1, -, MatrixLinearNs2338⟩ := core_arithmetic_mem_lem_478 D
  have m : ∀ a, ad D.L ℂ (w • mvpoly_poly_eq_lem_10 a) = w • ofRealHom.mapMatrix (ad D.L ℝ a) := fun a => by rw [matrix_linear_eq_zero_lem_1314, matrix_eq_lem_400]; rfl
  have z : ∀ s t u, ad D.L ℂ (w • mvpoly_poly_eq_lem_10 (r s)) * ad D.L ℂ (w • mvpoly_poly_eq_lem_10 (r t)) * ad D.L ℂ (w • mvpoly_poly_eq_lem_10 (r u)) = 0 := fun s t u => by
    simp only [m, smul_mul_assoc, mul_smul_comm, ← map_mul, (hr _ _ _).2, map_zero, smul_zero]
  have k : Commute (ad D.L ℂ (w • mvpoly_poly_eq_lem_10 (r s))) (ad D.L ℂ (w • mvpoly_poly_eq_lem_10 (r t))) := by
    rw [m, m]
    exact ((Commute.map (sub_eq_zero.1 (by rw [← matrix_linear_eq_lem_4996, (hr s t s).1, sum_eq_zero_lem_176])) _).smul_left _).smul_right _
  have := (((MatrixLinearNs2338 x hx).2.2.2 _ x' (A1 _ ((pow_three' _).trans (z t t t))) p).2.1 _ y (A1 _ ((pow_three' _).trans (z s s s)))).1 q
  rwa [show D.e2 (w • mvpoly_poly_eq_lem_10 (r s)) * D.e2 (w • mvpoly_poly_eq_lem_10 (r t)) = D.e2 (w • mvpoly_poly_eq_lem_10 (r u)) from (core_arithmetic_eq_lem_11994 k (z _ _ _) (z _ _ _)).symm.trans
    (congrArg matrixLinearDef_1088 (by rw [e, m, m, m, matrix_linear_eq_lem_7480, map_add, smul_add]))] at this
theorem core_arithmetic_eq_lem_14088 (p : MatrixLinearProductsNs (r s)) (q : MatrixLinearProductsNs (r t)) : MatrixLinearProductsNs (r u) := fun w a x b =>
  let ⟨_, c⟩ := q w a x b; (p w a _ c.1).imp fun _ => polynomial_rings_le_lem_990 e hr b c
theorem sum_eq_lem_20 (matrixLinearDef_936 : IsAbsExistsPred346) (linear_recurrence_eq_lem_486 : CoreArithmeticNs124) (s1 : ArtinGaloisNs46) (p : MatrixLinearProductsNs (r s)) (q : MatrixLinearProductsNs (r t)) (T : CoreArithmeticNs1322 (r u) h f) : ad D.L ℝ h *ᵥ r s = (2 : ℝ) • r s := by
  refine log_prop_of_val_lem T fun l hl w o => ?_
  by_contra z
  obtain ⟨_, G⟩ := matrixLinearDef_936 D
  obtain ⟨b, G, -⟩ := G.exists
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨C, c⟩ := tensor_liouville_le_lem_258 D.y₀
  obtain ⟨R, hR⟩ := exists_nat_ge (max (max (b : ℝ) (b * C)) (max ‖r u‖ (max ‖h‖ ‖f‖)))
  simp only [max_le_iff, Nat.cast_le] at hR
  obtain ⟨B, constantZero, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ absDef_436 4 R * ‖w‖ ^ 2 = B := ⟨_, by positivity, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ * (w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ r s) = B + 1 := ⟨_, div_mul_cancel₀ _ z⟩
  obtain ⟨τ, h_lt_hyp_930, hτ⟩ : ∃ τ : ℝ, 0 < τ ∧ μ ^ 2 * A 1 b + B + 1 = τ := ⟨_, by positivity, rfl⟩
  have im : 0 ≤ (I * τ).im := by simpa using h_lt_hyp_930.le
  obtain ⟨x', a1⟩ := q _ im _ x0
  obtain ⟨y, a2⟩ := p _ im _ a1.1
  have my := connectedComponentIn_subset _ _ a2.1
  have mvpoly_poly_eq_lem_1986 := (linear_recurrence_eq_lem_486 D b _ G ((pow_three' _).trans (hr s s s).2) p τ h_lt_hyp_930.le _ a1.1 y a2).2
  have polynomial_rings_eq_lem_4406 := s1 D R _ h f y τ (le_trans G.matrix_linear_le_lem_2338.1 hR.1.1) ⟨G.matrix_linear_le_lem_2338.2.1.trans hR.1.1, fun i j k => (G.matrix_linear_le_lem_2338.2.2 i j k).trans (Int.ofNat_le.2 hR.1.1)⟩
    my T hR.2.1 hR.2.2.1 hR.2.2.2 h_lt_hyp_930.le (fun v => ((linear_recurrence_eq_lem_486 D b _ G T.1 (core_arithmetic_eq_lem_14088 e hr p q) τ h_lt_hyp_930.le _ x0 y (polynomial_rings_le_lem_990 e hr x0 a1 a2)).1 v).trans
      ((mul_le_mul_of_nonneg_left (c v) b.cast_nonneg).trans ((mul_assoc _ _ _).ge.trans
        (mul_le_mul_of_nonneg_right hR.1.2 (sq_nonneg _))))) l w o
  have polynomial_rings_eq_lem_3516 := mvpoly_poly_eq_lem_28 my ((τ * μ) • r s) w
  rw [norm_le_lem_148] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  have polynomial_rings_exists_lem_690 := (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (show 1 ≤ 1 + τ by linarith) hl)
    (my.2.posSemidef.dotProduct_mulVec_nonneg w)).trans polynomial_rings_eq_lem_4406
  rw [_root_.zpow_neg_one, mul_inv_le_iff₀ (by positivity), hB] at polynomial_rings_exists_lem_690
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at polynomial_rings_eq_lem_3516
  rw [mul_assoc τ, hμ] at polynomial_rings_eq_lem_3516
  have core_arithmetic_le_lem_4402 : w ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ w ≤ B * (1 + τ) := polynomial_rings_exists_lem_690
  nlinarith [mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 (sq_nonneg μ), mul_nonneg constantZero h_lt_hyp_930.le]
end

theorem matrixDef_798 {h w : IsPolynomialRingsEqPred490 D.n ℚ} {l : ℤ} : IsComplexAnalyticEqPred180 (matrix_linear_prop_of_prime_lem_26 h) l (matrix_linear_prop_of_prime_lem_26 w) ↔ ad D.L ℚ h *ᵥ w = (l : ℚ) • w := by
  rw [IsComplexAnalyticEqPred180, matrix_linear_eq_lem_6016, funext_iff, funext_iff]
  simp only [matrix_linear_prop_of_prime_lem_26, Pi.smul_apply, smul_eq_mul]
  norm_cast
theorem combinatorics_graph_exists_lem_2 (matrixLinearDef_936 : IsAbsExistsPred346) (linear_recurrence_eq_lem_486 : CoreArithmeticNs124) (s1 : ArtinGaloisNs46) : IsAbsSumExistsPred12 := fun D R a N g s matrixLinearDef_216 p => by
  have q0 : submoduleMatrixMatrixDef_2 (0 : CoreArithmeticNs1920 D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have c0 : matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
  have artin_galois_eq_lem_1714 : ∀ s t u : Finset (Fin a), ad D.L ℚ (∑ j ∈ s, N j) * ad D.L ℚ (∑ j ∈ t, N j) * ad D.L ℚ (∑ j ∈ u, N j) = 0 :=
    fun s t u => by simp only [sum_mem_lem_2116, sum_mul, mul_sum, (matrixLinearDef_216.2.2 _ _ _).2, sum_const_zero]
  have hr : ∀ s t u : Finset (Fin a), ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (∑ j ∈ s, N j)) *ᵥ matrix_linear_prop_of_prime_lem_26 (∑ j ∈ t, N j) = 0 ∧
      ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (∑ j ∈ s, N j)) * ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (∑ j ∈ t, N j)) * ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (∑ j ∈ u, N j)) = 0 := fun s t u =>
    ⟨by simp only [matrix_linear_eq_lem_6016, sum_mem_lem_2116, sum_mulVec, mulVec_sum, fun i j => (matrixLinearDef_216.2.2 i j i).1, sum_const_zero, c0],
      by simp only [matrix_eq_lem_2154, ← matrix_eq_lem_2850, artin_galois_eq_lem_1714, q0]⟩
  have mvpolyPolyIdealDef_138 : ∀ t : Finset (Fin a), MatrixLinearProductsNs (matrix_linear_prop_of_prime_lem_26 (∑ j ∈ t, N j)) := fun t => by
    induction t using Finset.cons_induction with
    | empty =>
      refine fun w _ x m => ⟨x, m, ?_⟩
      rw [sum_empty, c0, show mvpoly_poly_eq_lem_10 (0 : IsPolynomialRingsEqPred490 D.n ℝ) = 0 from rfl, smul_zero, e2, sum_eq_zero_lem_176]
      simp
    | cons k t m ih =>
      have := core_arithmetic_eq_lem_14088 (s := {k}) (t := t) (u := cons k t m) (by rw [sum_cons, sum_singleton, matrix_linear_eq_lem_13676]) hr (by rw [sum_singleton]; exact p k) ih
      exact this
  have matrix_linear_eventually_of_submodule_lem_4 : ∀ (u : Finset (Fin a)) h f, PolynomialRingsNs1402 (∑ j ∈ u, N j) h f → ∀ t ⊆ u, IsComplexAnalyticEqPred180 (matrix_linear_prop_of_prime_lem_26 h) 2 (matrix_linear_prop_of_prime_lem_26 (∑ j ∈ t, N j)) := fun u h f T t m => by
    have := sum_eq_lem_20 (u := u) (s := t) (t := u \ t) (h := matrix_linear_prop_of_prime_lem_26 h) (f := matrix_linear_prop_of_prime_lem_26 f) (by rw [← matrix_linear_eq_lem_13676, add_comm, sum_sdiff m]) hr matrixLinearDef_936 linear_recurrence_eq_lem_486 s1 (mvpolyPolyIdealDef_138 _) (mvpolyPolyIdealDef_138 _)
      ⟨(pow_three' _).trans (hr u u u).2, by rw [matrix_linear_eq_lem_6016, T.2.1], by simpa only [IsComplexAnalyticEqPred180, Int.cast_ofNat] using (matrixDef_798 (l := 2)).2 T.2.2.1,
        by simpa only [IsComplexAnalyticEqPred180, Int.cast_neg, Int.cast_ofNat, neg_smul] using (matrixDef_798 (l := -2)).2 (T.2.2.2.trans (neg_smul _ _).symm)⟩
    simpa only [IsComplexAnalyticEqPred180, Int.cast_ofNat] using this
  obtain ⟨h, f, P, l, h1, h2, h3, h4, H⟩ := mvpoly_poly_exists_of_ideal_prime_lem g s matrixLinearDef_216.1 (e := fun k => ∑ j ∈ Iic k, N j) (fun k i => by
    rw [Finset.sum_apply]
    exact B.CombinatoricsGraphNs332.matrix_linear_eq_lem_192 (k := 0) g ⟨_, B.artin_galois_eq_lem_5532 _ fun j => matrix_linear_eq_lem_12876 (matrixLinearDef_216.2.1 j i), ((CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := 0) le_rfl).add (.coreArithmeticDef_56 le_rfl)).pow
      (.coreArithmeticDef_56 ((card_le_univ _).trans ((Fintype.card_fin a).trans_le matrixLinearDef_216.1)))⟩) (fun k => (pow_three' _).trans (artin_galois_eq_lem_1714 _ _ _))
    fun k h f T j m => matrixDef_798.1 (matrix_linear_eventually_of_submodule_lem_4 _ h f T _ (Iic_subset_Iic.2 m))
  exact ⟨h, f, P, l, h1, h2, h3, h4, fun k => ⟨(H k).1, fun j m => by
    simpa only [sum_singleton] using matrix_linear_eventually_of_submodule_lem_4 _ _ _ (H k).1 {j} (by simpa using m),
    fun j => matrixDef_798.2 (((H k).2.1 j).trans (zero_smul ℚ _).symm), fun i => ⟨matrixDef_798.2 ((H k).2.2 i).1, ((H k).2.2 i).2⟩⟩⟩

end PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs1412
