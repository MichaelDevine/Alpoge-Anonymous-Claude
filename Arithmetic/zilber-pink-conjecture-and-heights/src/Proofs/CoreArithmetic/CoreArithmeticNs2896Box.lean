import Proofs.CoreArithmetic.CoreArithmeticNs1060ArtinGaloisIff

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.CoreArithmeticNs2896
open ArtinGaloisNs298 ArtinGaloisNs298.C MatrixLinearNs2372 CoreArithmeticNs1418 CoreArithmeticNs1418.P CoreArithmeticNs1418.CoreArithmeticNs484 Matrix Complex Filter Topology Finset
open ArtinGaloisNs298.C.CoreArithmeticNs1060 hiding matrix_det_prod_ne_zero_lem core_arithmetic_le_lem_6802
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080)
open MatrixLinearNs2726 (CoreArithmeticNs2252 CoreArithmeticNs3798 IsMatrixLinearMemPred44)
variable {g : ℕ}

def Box (τ : ArtinGaloisNs1088 g) (z : MatrixLinearNs774 g) (w : ℂ) : Prop := ∃ α : Fin g → ℝ, (∀ j, |α j| ≤ 3) ∧
  (fun i => (z i).im) = τ.map im *ᵥ α ∧ (∀ i, |(z i).re| ≤ 2 * (g + 2) ^ 2) ∧ |w.re| ≤ 2 * (2 * (g + 2) ^ 2)

theorem matrix_det_prod_ne_zero_lem (artin_galois_eq_lem_6632 : CoreArithmeticNs2176) {τ : ArtinGaloisNs1088 g} (h : IsMatrixAbsExistsPred14 τ) {z : MatrixLinearNs774 g} {w : ℂ} (artin_galois_eq_lem_2998 : Box τ z w) {K l : ℝ} (hK : K = 6 * (g + 2) ^ 2)
    (hl : 2 * ∑ i, ∑ j, |(τ i j).im| + 1 - w.im / K ^ 2 ≤ l) : IsMatrixAbsExistsPred14 (sym (mvpoly_poly_le_of_submodule_lem (mvpolyPolySuppDef_10 τ) ((K : ℂ)⁻¹ • z) (w / K ^ 2 + l * I))) := by
  obtain ⟨α, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := artin_galois_eq_lem_2998
  have IsMatrixSumEqPred2 : sym (mvpolyPolySuppDef_10 τ) = τ := matrix_eq_lem_2478 h.1
  have matrixLinearDef_936 : (0 : ℝ) ≤ g := g.cast_nonneg
  have K0 : 0 < K := by rw [hK]; positivity
  refine (artin_galois_eq_lem_6632 g _ _ _ (K⁻¹ • α)).2 (IsMatrixSumEqPred2.symm ▸ h) (fun i => ?_) ?_ (fun i => ?_) (funext fun i => ?_) ?_
  · rw [Pi.smul_apply, smul_eq_mul, ← ofReal_inv, re_ofReal_mul, abs_mul, abs_of_pos (inv_pos.2 K0), inv_mul_le_iff₀ K0]
    nlinarith [a3 i]
  · rw [← ofReal_pow, add_re, div_ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, abs_div, abs_of_pos (pow_pos K0 2),
      div_le_iff₀ (pow_pos K0 2)]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ K by nlinarith) K0.le]
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 K0), mul_left_comm, inv_mul_le_iff₀ K0]
    nlinarith [mul_le_mul_of_nonneg_left (a1 i) (show (0 : ℝ) ≤ g + 1 by positivity)]
  · rw [IsMatrixSumEqPred2, mulVec_smul, ← a2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← ofReal_inv, im_ofReal_mul, smul_eq_mul]
  · rw [← ofReal_pow, add_im, div_ofReal_im, mul_I_im, ofReal_re]
    simp only [polynomialRingsDef_766, IsMatrixSumEqPred2]
    linarith

theorem core_arithmetic_le_lem_6802 {M R b : ℕ} (tac_step_4 : CoreArithmeticNs1418.CoreArithmeticNs3170 (g + 1) M b) (hb : b ≤ R) {n o : ℕ}
    (hn : n ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2) (ho : o ≤ R * R + 1) : 2 * (6 * (g + 2) ^ 2) < M ∧ 9 * (R * R) ≤ E 4 R ∧
      o * (M ^ (g + g) * ((g + 1) * (g + 1)) + M ^ (g + g) * ((g + 1) * (g + 1)) + n) + o ≤ E 4 R := by
  have hR : ContainsSpecialLinear R := tac_step_4.matrix_linear_mem_of_mvpoly_poly_lem_134.mono hb
  have h1 : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (4 + (g + 2) * 2) ≤ absDef_436 2 (g + 1 + 8) := Nat.pow_le_pow_right two_pos (by
    show _ ≤ 2 ^ (g + 2 + 7); rw [pow_add 2 (g + 2)]; omega)
  have h3 := (core_arithmetic_le_lem_1846 (show 2 ≤ 3 by norm_num) (g + 1 + 8)).trans tac_step_4.low
  have h4 := Nat.pow_lt_pow_left h1 two_ne_zero
  rw [pow_add, pow_mul] at h2
  have m : M ^ (2 * g) ≤ R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (tac_step_4.le.2.trans hb)
  have a : ∀ j, Le j R R := fun _ => Le.coreArithmeticDef_56 le_rfl
  have g1 : Le 0 R (g + 1) := Le.coreArithmeticDef_56 (tac_step_4.core_arithmetic_le_lem_1050.trans hb)
  have matrix_linear_le_lem_2040 : Le 2 R o := (Le.add ((a 0).mul (a 0)) Le.abelian_heights_le_lem_14 : Le 2 R (R * R + 1)).core_arithmetic_le_lem_78 ho
  have m1 : Le 2 R (M ^ (g + g) * ((g + 1) * (g + 1))) := (Le.coreArithmeticDef_56 (two_mul g ▸ m)).mul (g1.mul g1)
  have n1 : Le 4 R n := (Le.add (Le.mul (Le.pow g1 Le.abelian_heights_le_lem_14) (Le.coreArithmeticDef_56 m)) Le.abelian_heights_le_lem_14 : Le 4 R ((g + 1) ^ 2 * M ^ (2 * g) + 2)).core_arithmetic_le_lem_78 hn
  exact ⟨by omega, up (matrix_linear_prop_of_surj_lem_4 hR (Le.mul Le.abelian_heights_le_lem_14 ((a 0).mul (a 0)) : Le 2 R (9 * (R * R))).mono),
    up (matrix_linear_prop_of_surj_lem_4 hR (((matrix_linear_le_lem_2040.mono (k := 5)).mul (((m1.add m1).mono (k := 4)).add n1)).add (matrix_linear_le_lem_2040.mono (k := 6))).mono)⟩

theorem gen (core_arithmetic_iff_lem_726 : IsConvexLtPred) (matrix_linear_mem_lem_244 : IsSumExistsPred40) (sum_eq_lem_1098 : IsDetNeZeroPred8) (adj : IsMatrixLinearEqZeroPred12) (h_step_hyp_3546 : NormStruct40) (core_arithmetic_eq_lem_3076 : IsDerivInjCardExistsPred) (artin_galois_eq_lem_6632 : CoreArithmeticNs2176) (nz : PolynomialRingsNs300) (complex_analytic_subset_lem : ComplexAnalyticNs182) (artin_galois_exists_lem_670 : CoreArithmeticNs1770)
    (lim : CombinatoricsGraphNs804) {M b R : ℕ} (tac_step_4 : CoreArithmeticNs1418.CoreArithmeticNs3170 (g + 1) M b) (hb : b ≤ R) {I N : Type} [Fintype I] [DecidableEq I] [Fintype N]
    (artinGaloisDef_324 : Fintype.card I ≤ 9 * (R * R)) (cN : Fintype.card N ≤ R * R + 1) (y2 : IsMatrixLinearMemPred44 4 (complexAnalyticDef_34 I)) {τ : (I → ℝ) → ArtinGaloisNs1088 g}
    {Z : N × Bool → (I → ℝ) → MatrixLinearNs774 g} {U : N × Bool → polynomialRingsDef_1176 I} (IsWittSubspaceLtPred50 : ∀ i j, CoreArithmeticNs2090 (complexAnalyticDef_34 I) (3 * g + 9) fun x => τ x i j)
    (polynomialRingsDef_754 : ∀ k i, CoreArithmeticNs2090 (complexAnalyticDef_34 I) (3 * g + 9) fun x => Z k x i) (complexAnalyticDef_128 : ∀ k, CoreArithmeticNs2090 (complexAnalyticDef_34 I) (3 * g + 9) fun x => U k x) (h_eventually_hyp_96 : ∀ x, IsMatrixAbsExistsPred14 (τ x))
    (artin_galois_eq_lem_2998 : ∀ k x, Box (τ x) (Z k x) (U k x)) (z0 : ∀ o x, Z (o, false) x = 0) (h_step_hyp_11454 : ∀ o x, U (o, true) x = 0) (p0 : N)
    (u0 : ∀ x, U (p0, false) x = 0) : ∃ L₂, (∀ u ∈ complexAnalyticDef_34 I, u ∈ L₂) ∧ IsMatrixLinearMemPred44 (E 4 R) L₂ ∧ CardStruct90 L₂ 14 (E 4 R) ∧ (∀ x, mvpolyPolySuppDef_10 (τ x) ∈ ConvexMeasureNs1340 g) ∧
      (∀ o a, CoreArithmeticNs2090 L₂ 1 fun x => mvpolyPolyDef_182 M a (mvpolyPolySuppDef_10 (τ x), (2 * Real.pi * Complex.I) • Z (o, true) x)) ∧
        ∀ o, CoreArithmeticNs2090 L₂ 1 fun x => ex (U (o, false) x / 2) := by
  classical
  have hM1 : MatrixLinearNs1324 (g + 1) M := ⟨tac_step_4.low, dvd_trans ⟨16, rfl⟩ tac_step_4.dvd⟩
  have hM : MatrixLinearNs1324 g M := ⟨(abs_le_lem_1406 3 (by omega)).trans tac_step_4.low, hM1.2⟩
  obtain ⟨Λ, _, _, L, T, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706, matrix_linear_eq_lem_1684⟩ := core_arithmetic_eq_lem_3076.2 _ M b tac_step_4
  obtain ⟨ν, _, den, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := complex_analytic_subset_lem g M hM
  have cs : ∀ n, Fintype.card (complexAnalyticDef_106 n) ≤ n * n := fun n => by
    simpa using Fintype.card_subtype_le fun p : Fin n × Fin n => p.1 ≤ p.2
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := core_arithmetic_le_lem_6802 tac_step_4 hb mvpolyPolyDef_950 cN
  have MatrixLinearNs1918 : 65536 ≤ R := tac_step_4.matrix_linear_mem_of_mvpoly_poly_lem_134.mono hb
  have matrixDef_32 : g + 1 ≤ R := tac_step_4.core_arithmetic_le_lem_1050.trans hb
  have IsMatrixLinearExistsPred124 : M ≤ R := tac_step_4.le.1.trans hb
  have PolynomialRingsNs1248 : 65536 * R ≤ R * R := Nat.mul_le_mul_right R MatrixLinearNs1918
  have matrix_linear_eq_lem_9940 : E 3 b ≤ E 4 R := up (matrix_linear_le_lem_1746 3 hb)
  have matrix_linear_eq_lem_662 : E 4 b ≤ E 4 R := matrix_linear_le_lem_1746 4 hb
  generalize E 4 R = B at polynomial_rings_not_lem_24 convexMeasureDef_106 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 ⊢
  choose Φ cf hΦ using artin_galois_exists_lem_670 g M _ hM1 n1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 * (g + 2) ^ 2 := ⟨_, rfl⟩
  have K1 : ((6 * (g + 2) ^ 2 : ℕ) : ℝ) = K := by rw [hK]; push_cast; rfl
  have K0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by rw [hK]; positivity)
  rw [← ofReal_natCast, K1] at hΦ
  have IsMatrixSumEqPred2 : ∀ x, sym (mvpolyPolySuppDef_10 (τ x)) = τ x := fun x => matrix_eq_lem_2478 (h_eventually_hyp_96 x).1
  have matrix_linear_exists_lem_470 : ∀ x, mvpolyPolySuppDef_10 (τ x) ∈ ConvexMeasureNs1340 g := fun x => core_arithmetic_eq_lem_3076.1 _ _ ((IsMatrixSumEqPred2 x).symm ▸ h_eventually_hyp_96 x)
  have diff_matrix_det_eq_lem : ∀ k x, (mvpolyPolySuppDef_10 (τ x), (2 * Real.pi * Complex.I) • Z k x) ∈ absDef_316 g M := fun k x =>
    let ⟨α, a1, a2, _⟩ := artin_galois_eq_lem_2998 k x; ⟨matrix_linear_exists_lem_470 x, nz g M hM _ (matrix_linear_exists_lem_470 x) _ α a1 ((IsMatrixSumEqPred2 x).symm ▸ a2)⟩
  have abelianHeightsDef_260 : ∀ p, CoreArithmeticNs2090 (complexAnalyticDef_34 I) (3 * g + 9) fun x => mvpolyPolySuppDef_10 (τ x) p := fun p => IsWittSubspaceLtPred50 _ _
  have complexAnalyticDef_38 : ∀ (z : ℂ) k i, CoreArithmeticNs2090 (complexAnalyticDef_34 I) (3 * g + 9) fun x => (z • Z k x) i := fun z k i => sum_mem_lem_2050 z (polynomialRingsDef_754 k i)
  have complexAnalyticDef_66 : ∀ k, CoreArithmeticNs2090 (complexAnalyticDef_34 I) (3 * g + 9) fun x => U k x / K ^ 2 := fun k => by
    simpa only [div_eq_inv_mul] using sum_mem_lem_2050 ((K : ℂ) ^ 2)⁻¹ (complexAnalyticDef_128 k)
  have pc := fun k a => deriv_sum_eq_lem_72 (fun p => (core_arithmetic_exists_lem_510 h_step_hyp_3546 (abelianHeightsDef_260 p) y2).1) (fun i => (core_arithmetic_exists_lem_510 h_step_hyp_3546 (complexAnalyticDef_38 _ k i) y2).1)
    fun x => (prop_fld_68 a).1 _ (diff_matrix_det_eq_lem k x)
  have combinatorics_graph_eq_lem_5482 := fun k => core_arithmetic_eq_lem_4826 (core_arithmetic_exists_lem_510 h_step_hyp_3546 (complexAnalyticDef_128 k) y2).1
  have hs := fun x k l h => combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 (core_arithmetic_eq_lem_3076.1 _ _ (matrix_det_prod_ne_zero_lem artin_galois_eq_lem_6632 (h_eventually_hyp_96 x) (artin_galois_eq_lem_2998 k x) (l := l) hK h))
  obtain ⟨L₁, a1, a2, a3, -⟩ := (h_step_hyp_3546 I (complexAnalyticDef_34 I) 0 0 0 0).2.2.2.2 _ fun (a : (N × Bool) × CoreArithmeticNs2062 g M) x =>
    ex (U a.1 x / 2) * mvpolyPolyDef_182 M a.2 (mvpolyPolySuppDef_10 (τ x), (2 * Real.pi * Complex.I) • Z a.1 x)
  have s1 : ∀ a : (N × Bool) × CoreArithmeticNs2062 g M, IsPolynomialRingsEqPred1404 fun x =>
      ex (U a.1 x / 2) * mvpolyPolyDef_182 M a.2 (mvpolyPolySuppDef_10 (τ x), (2 * Real.pi * Complex.I) • Z a.1 x) :=
    fun a k => ((combinatorics_graph_eq_lem_5482 a.1).1 k).mul ((pc a.1 (.inl (.inr a.2))).1 k)
  have linear_recurrence_eq_lem_486 := lim I Λ _ _ _ L L₁ 10 B T
    (fun q k x => mvpoly_poly_le_of_submodule_lem (mvpolyPolySuppDef_10 (τ x)) ((K : ℂ)⁻¹ • Z k x) (U k x / K ^ 2 + (-Real.log q / Real.pi : ℝ) * Complex.I))
    (fun q a v => Real.exp (Real.pi * (-Real.log q / Real.pi) * K ^ 2) * ∑ d, cf a d * mvpolyPolyDef_182 M d (v, 0)) _
    (fun a p => Φ a.2 (mvpoly_poly_le_of_submodule_lem (mvpolyPolySuppDef_10 (τ p.1)) ((K : ℂ)⁻¹ • Z a.1 p.1) (U a.1 p.1 / K ^ 2), p.2))
    (by omega) (complex_analytic_eq_lem_494 t2 matrix_linear_eq_lem_9940) matrix_linear_le_lem_2088 (by omega) (by
      simp only [Fintype.card_prod, Fintype.card_bool]; omega)
    (by have := (cs (g + 1)).trans (Nat.mul_le_mul matrixDef_32 matrixDef_32); omega) t1 (fun p => core_arithmetic_mem_lem_1240 (matrix_linear_prop_lem_1706 p) matrix_linear_eq_lem_9940) (fun t => (matrix_linear_lt_lem_352 t).2)
    (fun q k p => core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_12404 artin_galois_eq_lem_6632 abelianHeightsDef_260 (complexAnalyticDef_38 _ k) (core_arithmetic_eq_lem_6902 (complexAnalyticDef_66 k) (core_arithmetic_mem_lem_984 _ _)) p) (by omega))
    (fun q a => ⟨sum_mem_lem_2050 _ (card_abs_sum_mem_lem_2 _ fun d => sum_mem_lem_2050 _ (core_arithmetic_mem_lem_1240 (matrix_linear_eq_lem_1684 d) matrix_linear_eq_lem_662)), fun t =>
      .const_mul (.fun_sum fun d _ => .const_mul (diff_eq_lem_48 core_arithmetic_iff_lem_726 sum_eq_lem_1098 hM1 d (matrix_linear_lt_lem_352 t).1) _) _⟩) s1
    (fun a x => by
      obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := (hΦ a.2 _ _ _).1 (matrix_linear_exists_lem_470 x) ⟨_, hs x a.1 _ le_rfl⟩
      refine ⟨u1.comp (x, 0) (((contDiff_pi.2 fun p => (core_arithmetic_exists_lem_510 h_step_hyp_3546 (core_arithmetic_eq_lem_12404 artin_galois_eq_lem_6632 abelianHeightsDef_260 (complexAnalyticDef_38 _ a.1) (complexAnalyticDef_66 a.1) p) y2).1 1).comp
        contDiff_fst).prodMk contDiff_snd).contDiffAt, core_arithmetic_eq_lem_20322.trans ?_⟩
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 K0), smul_smul, mul_inv_cancel_right₀ K0])
    (fun x₀ => by
      refine (eventually_congr (.of_forall fun p => imp_forall_iff)).2 (eventually_all.2 fun k => ?_)
      obtain ⟨h, hh⟩ : ∃ h : (I → ℝ) → ℝ, h = fun x => 2 * ∑ i, ∑ j, |(τ x i j).im| + 1 - (U k x).im / K ^ 2 :=
        ⟨_, rfl⟩
      have ch : Continuous h := hh ▸ ((continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_im.comp ((core_arithmetic_exists_lem_510 h_step_hyp_3546 (IsWittSubspaceLtPred50 _ _) y2).1 0).continuous).abs)).add continuous_const).sub
          ((continuous_im.comp ((core_arithmetic_exists_lem_510 h_step_hyp_3546 (complexAnalyticDef_128 k) y2).1 0).continuous).div_const _)
      filter_upwards [(ch.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (lt_add_one (h x₀)),
        continuous_snd.continuousAt.eventually_lt continuousAt_const (Real.exp_pos (-((h x₀ + 1) * Real.pi)))] with p p1 p2 p0
      have hl : h p.1 ≤ -Real.log p.2 / Real.pi := p1.le.trans ((le_div_iff₀ Real.pi_pos).2
        (le_neg.1 ((Real.log_le_iff_le_exp p0).2 p2.le)))
      rw [hh] at hl
      refine ⟨matrix_linear_eq_lem_12402 _ (matrix_det_prod_ne_zero_lem artin_galois_eq_lem_6632 (h_eventually_hyp_96 _) (artin_galois_eq_lem_2998 k _) hK hl), fun a => Eq.trans ?_ ((hΦ a _ _ _).2 _ (hs _ k _ hl))⟩
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, neg_neg, Real.exp_log p0]) a1
  obtain ⟨L₂, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := (h_step_hyp_3546 I (complexAnalyticDef_34 I) B 0 0 0).2.2.2.2 (N × ((CoreArithmeticNs2062 g M ⊕ CoreArithmeticNs2062 g M) ⊕ ν) ⊕ N)
    (Sum.elim (fun a x => Sum.elim (log_sum_prod_exists_lem M) (fun a p => (den a p)⁻¹) a.2
      (mvpolyPolySuppDef_10 (τ x), (2 * Real.pi * Complex.I) • Z (a.1, true) x)) fun o x => ex (U (o, false) x / 2))
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have m1 : ∀ o a, CoreArithmeticNs2090 L₁ 1 fun x => log_sum_prod_exists_lem M a (mvpolyPolySuppDef_10 (τ x), (2 * Real.pi * Complex.I) • Z (o, true) x) := by
    rintro o (a | a)
    · simpa only [z0, u0, smul_zero, x0, one_mul, log_sum_prod_exists_lem,
        Sum.elim_inl] using a3 ((p0, false), a)
    · simpa only [h_step_hyp_11454, x0, one_mul, log_sum_prod_exists_lem, Sum.elim_inr] using a3 ((o, true), a)
  have linear_recurrence_eq_lem_500 := core_arithmetic_prop_of_card_lem_30 adj (by omega) linear_recurrence_eq_lem_486 (fun f hf k => by
      rcases a1 f hf with u | ⟨a, rfl | rfl⟩
      exacts [(y2 f u).1 k, reCLM.contDiff.comp (s1 a k), imCLM.contDiff.comp (s1 a k)])
    (by simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] using convexMeasureDef_106)
    (by
      rintro (a | o)
      exacts [(pc _ _).1, (combinatorics_graph_eq_lem_5482 _).1])
    (by
      rintro (⟨o, a | a⟩ | o)
      · exact ⟨_, _, core_arithmetic_mem_lem_1240 (m1 o a) (by omega), core_arithmetic_mem_lem_984 _ 1, fun x => ⟨one_ne_zero, one_mul _⟩⟩
      · obtain ⟨⟨P, p1, p2⟩, core_arithmetic_ne_zero_lem_70⟩ := core_arithmetic_eq_lem_9840 a
        exact ⟨_, _, core_arithmetic_mem_lem_984 _ 1, core_arithmetic_mem_lem_1240 ((h_step_hyp_3546 I L₁ 1 _ 0 0).2.2.2.1 _ _ P (m1 o) p1) (by omega), fun x => by
          rw [← p2 _ (diff_matrix_det_eq_lem _ x)]; exact ⟨core_arithmetic_ne_zero_lem_70 _ (diff_matrix_det_eq_lem _ x), mul_inv_cancel₀ (core_arithmetic_ne_zero_lem_70 _ (diff_matrix_det_eq_lem _ x))⟩⟩
      · obtain ⟨z, -, hz⟩ := matrix_linear_mem_lem_244 g M 0 0 hM.nat_deg_exists_lem_2 hM.IsCoreArithmeticEqPred2
        refine ⟨_, _, core_arithmetic_mem_lem_1240 (card_abs_sum_mem_lem_2 univ fun d => sum_mem_lem_2050 (z d) (a3 ((o, false), d, none, none))) (by omega), core_arithmetic_mem_lem_984 _ 1,
          fun x => ⟨one_ne_zero, ?_⟩⟩
        have e : (fun u : MatrixLinearNs774 g => mvpolyPolySumDef_62 none u * mvpolyPolySumDef_62 none u * complexAnalyticDef_58 0 u) = 1 := funext fun u => by simp [mvpolyPolySumDef_62, complexAnalyticDef_58]
        simp only [z0, smul_zero, mvpolyPolyDef_182, e, mul_left_comm (z _), ← mul_sum, ← mul_div_assoc (z _), ← sum_div,
          ← hz 1 (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726) _ (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 (matrix_linear_exists_lem_470 x)), Sum.elim_inr]
        rw [mul_comm, P.MatrixLinearNs2180, div_self (core_arithmetic_ne_zero_lem_236 sum_eq_lem_1098 hM (matrix_linear_exists_lem_470 x) 0)])
    fun f hf => (c1 f hf).imp_left (a2 f)
  exact ⟨L₂, c2, (combinatoricsGraphDef_634 (core_arithmetic_eq_lem_2402 y2 (by omega)) (by
    rintro (a | o)
    · refine ⟨(pc _ _).1, fun j => ?_⟩
      have d := fun ξ => show CoreArithmeticNs2090 L₂ (M * 1) fun x => fderiv ℂ (Sum.elim (log_sum_prod_exists_lem M) (fun a p => (den a p)⁻¹) a.2)
          (mvpolyPolySuppDef_10 (τ x), (2 * Real.pi * Complex.I) • Z (a.1, true) x) ξ by
        obtain ⟨P, p1, p2⟩ := (prop_fld_68 a.2).2 ξ
        rw [funext fun x => p2 _ (diff_matrix_det_eq_lem (a.1, true) x)]
        exact (h_step_hyp_3546 I L₂ 1 M 0 0).2.2.2.1 _ _ P (fun b => matrix_linear_eq_lem_12938 (.inl (a.1, b))) p1
      rw [Sum.elim_inl, (pc (a.1, true) a.2).2 j]
      exact core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_6902 (card_abs_sum_mem_lem_2 _ fun p => core_arithmetic_eq_lem_24750 (core_arithmetic_eq_lem_20576 c2 ((core_arithmetic_exists_lem_510 h_step_hyp_3546 (abelianHeightsDef_260 p) y2).2 j)) (d _))
        (card_abs_sum_mem_lem_2 _ fun i => core_arithmetic_eq_lem_24750 (core_arithmetic_eq_lem_20576 c2 ((core_arithmetic_exists_lem_510 h_step_hyp_3546 (complexAnalyticDef_38 _ _ i) y2).2 j)) (d _))) (by omega)
    · refine ⟨(combinatorics_graph_eq_lem_5482 _).1, fun j => ?_⟩
      rw [Sum.elim_inr, (combinatorics_graph_eq_lem_5482 (o, false)).2 j]
      exact core_arithmetic_mem_lem_1240 (sum_mem_lem_2050 _ (core_arithmetic_eq_lem_24750 (matrix_linear_eq_lem_12938 (.inr o)) (core_arithmetic_eq_lem_20576 c2 ((core_arithmetic_exists_lem_510 h_step_hyp_3546 (complexAnalyticDef_128 _) y2).2 j)))) (by omega))), linear_recurrence_eq_lem_500, matrix_linear_exists_lem_470,
    fun o a => matrix_linear_eq_lem_12938 (.inl (o, .inl (.inr a))), fun o => matrix_linear_eq_lem_12938 (.inr o)⟩

end MixedShimuraBounds.CoreArithmeticNs2896
