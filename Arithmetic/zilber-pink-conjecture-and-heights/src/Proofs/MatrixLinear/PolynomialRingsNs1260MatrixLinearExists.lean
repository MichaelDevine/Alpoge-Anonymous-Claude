import Proofs.CoreArithmetic.GWittSubspaceNs304
import Proofs.ComplexAnalytic.PolynomialRingsNs1260MatrixEq36

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
open Matrix Complex PureShimura.PolynomialRingsNs280 PureShimura.H Filter Topology Metric PureShimuraBounds.H PureShimuraBounds.H.G
open PureShimuraBounds.K (Sc CoreArithmeticNs1070 absDef)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs908 ConvexMeasureNs104 combinatorics_graph_iff_lem_272 combinatorics_graph_iff_lem_448 combinatorics_graph_iff_lem_126)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
open PureShimura.N (MatrixLinearNs34)
open PureShimura.L (artinGaloisDef_1108)
variable {s : Sc} {D : PolynomialRingsNs280}
theorem matrix_linear_exists_of_abs_lem_12 {c : ℕ} (h : coreArithmeticDef_490 D c) : ∀ (g : CoreArithmeticNs1034) (R : CoreArithmeticInjNs2 D g) (a : MatrixLinearNs2678 g), a.IsAnalyticLtPred → ∀ t ∈ closedBall a.c (a.R / 2), ∀ j,
    Eqv D (2 ^ c) (R.pt j (a.β a.c)) (R.pt j (a.β t)) := fun g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact matrix_linear_eq_lem_4676 (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.matrix_linear_eq_lem_6810 j).comp ha.2.1 ha.2.2) t b)
theorem matrix_linear_eq_lem_7330 {c : ℕ} (u : coreArithmeticDef_490 D c) : coreArithmeticDef_244 D c := fun g R k a ha => by
  have h := matrix_linear_exists_of_abs_lem_12 u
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

namespace PureShimura.MatrixLinearNs1216.Ab
open Matrix PureShimura.L PureShimura.PolynomialRingsNs280 PureShimura.MatrixLinearNs806.MatrixLinearNs160 Filter PureShimuraBounds.H.G
open PureShimuraBounds.K (Sc CoreArithmeticNs1070 absDef)
open PureShimura.WittSubspaceNs26 (matrix_linear_eq_of_matrix_lem_974)
open MatrixLinearNs2372 (matrixMatrixDef_80)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746)
open MatrixLinearNs2372.ComplexAnalyticNs108.G (artin_galois_le_lem_50 norm_le_lem_362 artin_galois_le_lem_500 matrix_eq_lem_1328 matrix_eq_lem_958 matrix_iff_lem_2 core_arithmetic_le_lem_288 card_abs_le_of_matrix_lem_26 matrix_linear_eq_of_matrix_lem_1126 matrix_linear_lt_of_matrix_lem_10 matrix_linear_eq_of_matrix_lem_1168 matrixLinearDef_486 card_le_of_matrix_lem_12 matrix_eq_lem_2762
  matrix_eq_lem_998)
variable {s : Sc} {D : PolynomialRingsNs280}
theorem matrix_linear_eq_lem_7422 (submoduleDef_176 : Z s D) : WittSubspaceNs304 s 15 (coreArithmeticDef_2480 D) := by
  have := submoduleDef_176.polynomial_rings_eq_lem_2
  let W := (matrix_linear_mem_lem_2370 D.L ℤ).det • (matrix_linear_mem_lem_2370 D.L ℤ).adjugate
  have he := ((((CoreArithmeticNs2626.polynomialRingsDef_42 (s := s) (w := fun (p : CoreArithmeticNs1920 D.n ℝ × CoreArithmeticNs1920 D.n ℝ) B => AbelianHeightsNs314 B p.1 ∧ AbelianHeightsNs314 B p.2) fun _ _ => And.left).core_arithmetic_mem_lem_6
    (.const (C := submoduleDef_244 W) submoduleDef_176.w)).core_arithmetic_mem_lem_6 (CoreArithmeticNs2626.polynomialRingsDef_42 fun _ _ => And.right).mvpoly_poly_eq_lem_4).core_arithmetic_mem_lem_6 (.const submoduleDef_176.tensorKronecker.1)).up 3
  unfold CoreArithmeticNs2626 PureShimuraBounds.H.MatrixLinearNs1840 at he
  have := CoreArithmeticNs1070.convex_measure_le_lem_54 (s := s) (j := 3)
  generalize s.convex_measure_le_lem_54 3 = e at *
  obtain ⟨c, _, hc⟩ := suppCoeffSumDef_2 s ((D.n * D.n : ℕ) * ((D.n * D.n).factorial * ((D.n : ℝ) + 1) ^ (D.n * D.n)))
    (D.n * D.n * ((D.n * D.n).factorial * (D.n + 1) ^ (D.n * D.n))) (2 + e * (D.n * D.n))
  have δ0 : 0 < ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℝ) ^ 2 := sq_pos_iff.2 ((Int.cast_det _).trans_ne (det_ne_zero_lem_14 (R := ℝ) D.mem))
  have h_step_hyp_40694 : submoduleDef_244 W * matrix_linear_mem_lem_2370 D.L ℝ = ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℝ) ^ 2 • 1 := (matrix_eq_lem_284 W (matrix_linear_mem_lem_2370 D.L ℤ)).symm.trans (by
    rw [smul_mul_assoc, adjugate_mul, sq, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← matrix_eq_lem_2916]
    exact (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _).trans (congrArg _ (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _)))
  have complexAnalyticDef_134 : ∀ a b, ((a * W * bᵀ * matrix_linear_mem_lem_2370 D.L ℤ).trace : ℤ) = matrixLinearDef_486 (submoduleDef_244 W) (matrix_linear_mem_lem_2370 D.L ℝ) (submoduleDef_244 a) (submoduleDef_244 b) := fun a b => by
    rw [← card_abs_le_lem_106]
    change (submoduleDef_244 _).trace = _
    rw [matrix_eq_lem_284, matrix_eq_lem_284, matrix_eq_lem_284]
    rfl
  refine ⟨c, ⟨absDef s _ _⟩, fun U y N v n x B o p hB hN hx li st => ?_⟩
  have hH := WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 o.1
  have witt_subspace_eq_lem_336 := sum_eq_lem_32 h_step_hyp_40694 o.1
  have c0 : Commute (ad D.L ℝ y) (submoduleDef_244 v) := sub_eq_zero.1 ((matrix_linear_iff_lem_208 p o y).2 o.2.2)
  have c1 : matrixDef_210 D.L y * submoduleDef_244 v = submoduleDef_244 v * matrixDef_210 D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  let φ : Module.End ℝ (CoreArithmeticNs1920 D.n ℝ) := LinearMap.mulRight ℝ (submoduleDef_244 v) - LinearMap.mulLeft ℝ (submoduleDef_244 v)
  have hφ : ∀ z, φ (submoduleDef_244 z) = submoduleDef_244 (z * v - v * z) := fun z => by rw [core_arithmetic_eq_lem_23364, matrix_eq_lem_284, matrix_eq_lem_284]; rfl
  let CombinatoricsGraphNs1094 : Matrix (Fin n) (Fin n) ℤ := of fun i j => (x i * W * (x j)ᵀ * matrix_linear_mem_lem_2370 D.L ℤ).trace
  let h_matrix_hyp_2 : Matrix (Fin n) (Fin n) ℤ := of fun i j => ((x i * v - v * x i) * W * (x j * v - v * x j)ᵀ * matrix_linear_mem_lem_2370 D.L ℤ).trace
  have := MatrixLinearNs2372.ComplexAnalyticNs108.polynomial_rings_prop_of_mvpoly_poly_lem_702 _ (matrixLinearDef_486 (submoduleDef_244 W) (matrix_linear_mem_lem_2370 D.L ℝ)) (LinearMap.mulRight ℝ (matrixDef_210 D.L y) ∘ₗ LinearMap.mulLeft ℝ (matrixDef_210 D.L y)) φ n
    (fun i => submoduleDef_244 (x i)) (N ^ 2) ((Int.castRingHom ℝ).mapMatrix CombinatoricsGraphNs1094) ((Int.castRingHom ℝ).mapMatrix h_matrix_hyp_2)
    (fun u w => (witt_subspace_eq_lem_336 u w).trans ((congrArg _ (matrix_linear_eq_of_matrix_lem_1168 (matrix_linear_eq_of_matrix_lem_1126 hH.inv.posSemidef) (IsMatrixSumEqPred2 o.1) _ _)).trans (witt_subspace_eq_lem_336 w u).symm))
    (fun u hu => (mul_pos δ0 (matrix_linear_lt_of_matrix_lem_10 hH.inv hH hu)).trans_eq (witt_subspace_eq_lem_336 u u).symm)
    (LinearMap.ext fun z => by
      change matrixDef_210 D.L y * (z * submoduleDef_244 v - submoduleDef_244 v * z) * matrixDef_210 D.L y =
        matrixDef_210 D.L y * z * matrixDef_210 D.L y * submoduleDef_244 v - submoduleDef_244 v * (matrixDef_210 D.L y * z * matrixDef_210 D.L y)
      linear_combination (norm := noncomm_ring) -(matrixDef_210 D.L y * z * c1) - c1 * z * matrixDef_210 D.L y)
    (fun u => (witt_subspace_eq_lem_336 _ _).trans_le ((mul_le_mul_of_nonneg_left ((card_le_of_matrix_lem_12 hH (tensorLiouvilleDef_20 p) (matrix_linear_le_lem_512 p o) (polynomialRingsDef_1072 p o)).1 u) δ0.le).trans_eq
      ((mul_left_comm _ _ _).trans (congrArg _ (witt_subspace_eq_lem_336 u u).symm)))) li
    (fun i => submodule_eq_lem_40 x ▸ matrix_linear_mem_lem_1356 o.1 st (submodule_mem_lem_328 ⟨i, rfl⟩)) (fun i j => ⟨complexAnalyticDef_134 _ _, by rw [hφ, hφ]; exact complexAnalyticDef_134 _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · exact Or.inl fun z hz => sub_eq_zero.1 (matrix_linear_mem_of_submodule_lem_68 φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) z hz)
  have e' : (((Int.castRingHom ℝ).mapMatrix CombinatoricsGraphNs1094).adjugate * (Int.castRingHom ℝ).mapMatrix h_matrix_hyp_2).trace =
      ((CombinatoricsGraphNs1094.adjugate * h_matrix_hyp_2).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e'] at h1 h2
  refine Or.inr ⟨(CombinatoricsGraphNs1094.adjugate * h_matrix_hyp_2).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn : n ≤ D.n * D.n := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin] at this
    have mvpoly_poly_eq_lem_1986 : 1 ≤ B ^ e := one_le_pow₀ (by linarith)
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix CombinatoricsGraphNs1094 i j| ≤ ((D.n : ℝ) + 1) * B ^ e := fun i j => by
      have := card_abs_le_of_matrix_lem_26 (he (submoduleDef_244 (x i), submoduleDef_244 (x j)) B hB ⟨matrix_iff_lem_2.2 (hx i), matrix_iff_lem_2.2 (hx j)⟩)
      rw [Pi.one_apply, abs_one, Fintype.card_fin] at this
      exact ((congrArg abs (complexAnalyticDef_134 (x i) (x j))).trans_le this).trans (by linarith)
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((D.n : ℝ) + 1) * B ^ e := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left D.n.cast_nonneg) mvpoly_poly_eq_lem_1986
    calc _ ≤ ((D.n * D.n : ℕ) : ℝ) * B ^ 2 * ((D.n * D.n).factorial * (((D.n : ℝ) + 1) * B ^ e) ^ (D.n * D.n)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · have t : ∀ {m} {A : CoreArithmeticNs1920 m ℤ}, CoreArithmeticNs1746 l A → (l : ℤ) ∣ A.trace := fun h => Finset.dvd_sum fun q _ => h q q
    exact Int.natCast_dvd.1 (t (matrix_eq_lem_2762 _ fun i j =>
      t (matrix_eq_lem_998 (matrix_eq_lem_998 (matrix_eq_lem_998 (matrix_zmod_eq_zero_lem_2 (hl i)) W) (x j * v - v * x j)ᵀ) (matrix_linear_mem_lem_2370 D.L ℤ))))
end PureShimura.MatrixLinearNs1216.Ab
