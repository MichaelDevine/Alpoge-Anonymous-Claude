import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalyticLePart2
import Proofs.ComplexAnalytic.MatrixLinearNs1842ComplexAnalyticEq
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4)
open MvPolynomial (eval)

theorem exp_norm_le_lem_10 {d : Type} [Fintype d] {Z : ℝ} {w : d → ℂ} (h : IsExpAbsExistsPred Z w) : ‖w‖ ≤ Real.exp Z := by
  obtain ⟨q, a, hq, -, ha⟩ := h
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos Z).le).2 fun i => ?_
  rw [(ha i).2, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast hq)).trans (ha i).1
theorem witt_subspace_prop_lem_1006 {d : Type} {Z Z' : ℝ} {w : d → ℂ} (h : IsExpAbsExistsPred Z w) (IsConvexMeasureExistsPred82 : Z ≤ Z') : IsExpAbsExistsPred Z' w := by
  obtain ⟨q, a, hq, h1, ha⟩ := h
  have := Real.exp_le_exp.2 IsConvexMeasureExistsPred82
  exact ⟨q, a, hq, h1.trans this, fun i => ⟨(ha i).1.trans this, (ha i).2⟩⟩
theorem exp_norm_eq_lem_4 (u : ℂ) : ‖ex u‖ = Real.exp (-(2 * Real.pi * u.im)) := by
  rw [ex, Complex.norm_exp]; simp

theorem complex_analytic_prop_lem_84 (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (core_arithmetic_eq_lem_7086 : MatrixLinearNs1428.MatrixZmodStruct) (complex_analytic_eq_lem_944 : MatrixLinearNs1428.IsMvpolyPolyAbsNeZeroPred4) (analytic_eq_lem_38 : MatrixLinearNs1428.IsMvpolyPolyAnalyticExistsPred2) (uniq : IsMvpolyPolyContMemPred) (artin_galois_eq_lem_6632 : IsCoreArithmeticExistsPred514)
    (move : PolynomialRingsStruct36) (two : MeasurableExpNormStruct) (matrix_linear_le_lem_2338 : IsMatrixLinearExistsPred296) (h_step_hyp_28986 : MvpolyPolyStruct50) (h_step_hyp_27110 : MvpolyPolyAbsStruct36) (h_step_hyp_16652 : MvpolyPolyContStruct6) (matrix_linear_eq_lem_2406 : IsNormMemPred2) (matrix_linear_le_lem_506 : IsComplexAnalyticExistsPred14) (ch : PolynomialRingsMapsNs)
    (ind : ComplexAnalyticStruct) (bp : MatrixLinearNs1156) : IsMvpolyPolyExpExistsPred6 := by
  classical
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := mvpoly_poly_exp_le_lem_12 h_step_hyp_16924 complex_analytic_eq_lem_944 uniq artin_galois_eq_lem_6632 move two matrix_linear_le_lem_2338 ch
  obtain ⟨c, hc⟩ := complex_analytic_le_lem_44 c₁ C 0
  refine ⟨c, fun G G' d e _ _ X h S Γ f π hX log_height_finrank_log_le_lem_8 hz hS hcon hO hf => ?_⟩
  obtain ⟨n1, -⟩ := hc X hX
  obtain ⟨r, ε, a, o, D, hr, hε, coeff_ne_zero_of_val_lem, hD, ho, hfin, hnon, hcard, hsep, log_height_finrank_le_lem_62⟩ :=
    bp d h X hX log_height_finrank_log_le_lem_8 (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := coeff_ne_zero_of_val_lem a (mem_ball_self hε) I analytic_mem_lem_2
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_le_hyp_11368 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have h_step_hyp_39882 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have val_fld_1626 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  generalize X ^ (c₁ + 1) = Y at hXY h_le_hyp_11368 h_step_hyp_39882 val_fld_1626 n1
  generalize X ^ c = W at n1 hf ⊢
  have nb : ‖convex_measure_eq_lem_4730 r a I‖ ≤ Real.exp Y := by
    have := exp_norm_le_lem_10 (log_height_finrank_le_lem_62 0 1 one_pos zero_le_one)
    simp only [Nat.cast_zero, zero_div, zero_smul, add_zero, Nat.cast_one, Real.log_one] at this
    exact this.trans (Real.exp_le_exp.2 h_le_hyp_11368)
  have no : ‖o‖ ≤ 2 * Real.exp Y := by
    have := exp_norm_le_lem_10 (log_height_finrank_le_lem_62 1 1 one_pos le_rfl)
    simp only [Nat.cast_one, div_one, one_smul, add_zero, Real.log_one] at this
    have a1 := norm_sub_le (convex_measure_eq_lem_4730 r a I + o) (convex_measure_eq_lem_4730 r a I)
    rw [add_sub_cancel_left] at a1
    linarith [Real.exp_le_exp.2 h_le_hyp_11368]
  have core_arithmetic_le_lem_1694 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have y2 : 1 ≤ Real.exp (C * Y ^ 3) := Real.one_le_exp val_fld_1626
  have h_val_hyp_172 : 3 * (Real.exp (C * Y ^ 3) * Real.exp Y) ≤ Real.exp W := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show 2 + (C * Y ^ 3 + Y) ≤ W by linarith))
    rw [Real.exp_add, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp 2]
  have IsWittSubspaceLtPred50 : Real.exp Y ≤ Real.exp (C * Y ^ 3) * Real.exp Y := le_mul_of_one_le_left (by linarith) y2
  have h_eventually_hyp_96 : ‖convex_measure_eq_lem_4730 r a I‖ + 1 ≤ Real.exp W := by linarith
  obtain ⟨σ, a₀, k, h_step_hyp_7150, hc0, hR, hk, h_step_hyp_18782, h_step_hyp_45128, hgen, hrep⟩ := short _ _ _ e _ S Γ _ o _ Y _ f π hS hf
    (by nlinarith [mul_le_mul_of_nonneg_left no (zero_le_one.trans y2)]) hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_le_hyp_11368))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (core_arithmetic_eq_lem_7086 _ _ e _ S Γ hS hcon.nonempty _ hb)
    (complex_analytic_prop_of_mvpoly_poly_lem_18 h_step_hyp_16924 hS complex_analytic_eq_lem_944 h_step_hyp_28986 h_step_hyp_27110 h_step_hyp_16652 hcon.isPreconnected hD ho)
  have h_le_hyp_2840 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have prop_fld_1940 := (exp_le_lem_650 k 0 W (by linarith) (by simp; linarith)).1
  have h₀ : a₀.β 0 ∈ ArtinGaloisNs2080 G' := h_step_hyp_7150.2.2 (by rw [hc0]; exact mem_ball_self h_step_hyp_7150.1)
  obtain ⟨ε', hε', h_step_hyp_47996⟩ := lin_indep_submodule_exists_lem_2 h_step_hyp_16924 hS matrix_linear_eq_lem_2406 hf hb h_eventually_hyp_96
  obtain ⟨y, hy, hind⟩ := ind d a (min ε (min ε' 1)) (lt_min hε (lt_min hε' one_pos))
  have h_eq_hyp_4602 := coeff_ne_zero_of_val_lem y (ball_subset_ball (min_le_left _ _) hy)
  have hya : dist y a < min ε' 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyb : convex_measure_eq_lem_4730 r y I ∈ ball (convex_measure_eq_lem_4730 r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_left _ _))
  have h_mem_hyp_3566 : ∀ u ∈ MatrixLinearNs4, ‖convex_measure_eq_lem_4730 r y u‖ ≤ Real.exp W := by
    intro u hu
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos W).le).2 ?_
    rintro (_ | i)
    · have a1 : ‖(r : ℂ) * ex I‖ ≤ Real.exp Y := (norm_le_pi_norm (convex_measure_eq_lem_4730 r a I) none).trans nb
      show ‖(r : ℂ) * ex u‖ ≤ _
      rw [norm_mul, exp_norm_eq_lem_4, Complex.norm_real, Real.norm_of_nonneg hr.le] at a1 ⊢
      have hu' : 0 < u.im := hu
      have a2 : Real.exp (-(2 * Real.pi * u.im)) ≤ Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8 := by
        rw [← Real.exp_add, I_im]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_le_four, Real.pi_pos])
      calc _ ≤ r * (Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8) := by gcongr
        _ ≤ Real.exp Y * Real.exp 8 := by rw [← mul_assoc]; gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    · have a1 : ‖a i‖ ≤ ‖convex_measure_eq_lem_4730 r a I‖ := norm_le_pi_norm (convex_measure_eq_lem_4730 r a I) (some i)
      have a2 := (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_right _ _))
      rw [dist_eq_norm] at a2
      show ‖y i‖ ≤ _
      linarith [norm_sub_norm_le (y i) (a i)]
  obtain ⟨h_finrank_le_hyp_52, h_step_hyp_47926⟩ := polynomial_rings_prop_lem_342 h_step_hyp_16924 analytic_eq_lem_38 uniq hS hO h_eq_hyp_4602
  obtain ⟨T₀, hT₀, hTS, h_step_hyp_50610⟩ := hO (convex_measure_eq_lem_4730 r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, MatrixLinearNs118 S r y β ∧ β I = IsAbsEqPred26 γ (T₀.equivFin.symm i).1 ∧
      ∀ (G'' : ℕ) (F : complexAnalyticDef_90 G' → complexAnalyticDef_90 G''), AnalyticOnNhd ℂ F (ArtinGaloisNs2080 G') → Set.MapsTo F (ArtinGaloisNs2080 G') (ArtinGaloisNs2080 G'') →
        Eqv (Real.exp W) (sym (F (a₀.β 0))) (sym (F (f (β I).1))) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', matrix_linear_eq_lem_9940⟩ := h_step_hyp_47996 _ hyb _ hq
    obtain ⟨γ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_finrank_le_hyp_52 I analytic_mem_lem_2 _ (hS.schemes_curves_eq_lem_248 γ.1 γ.2 _ hq)
    refine ⟨β, γ.1, γ.2, hβ, e1, fun G'' F hF hF' => ?_⟩
    obtain ⟨_, -, E2⟩ := matrix_linear_le_lem_506 G''
    have m1 : f (IsAbsEqPred26 γ.1 q').1 ∈ ArtinGaloisNs2080 G' :=
      hf.mem (convex_measure_eq_lem_4730 r a I, IsAbsEqPred26 γ.1 q') (hS.schemes_curves_eq_lem_248 γ.1 γ.2 _ hq') (show ‖convex_measure_eq_lem_4730 r a I‖ ≤ _ by linarith)
    have log_sum_prod_exists_lem : f (β I).1 ∈ ArtinGaloisNs2080 G' := hf.mem _ (hβ.2 I analytic_mem_lem_2) (h_mem_hyp_3566 I analytic_mem_lem_2)
    obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := ((ch _ k a₀ h_step_hyp_7150).1 a' hst).2.2 G'' F hF hF'
    have e2 : Eqv (2 ^ k) (sym (F (a₀.β a₀.c))) (sym (F (a'.β a'.c))) := ((ch _ k _ matrix_linear_le_lem_2040).1 _ polynomial_rings_le_lem_1078).2.1
    have core_arithmetic_eq_lem_18972 : f (IsAbsEqPred26 γ.1 q').1 = complexAnalyticDef_36 (π γ) (f q'.1) := hf.zmod_eq_lem_226 γ (convex_measure_eq_lem_4730 r a I, q') hq'
    rw [hc0, e0, ← core_arithmetic_eq_lem_18972] at e2
    have matrix_linear_eq_lem_662 := matrix_linear_eq_lem_9940 γ.1 γ.2 G'' F hF hF'
    rw [← e1] at matrix_linear_eq_lem_662
    have matrix_linear_eq_lem_8308 := (((E2 _ (hF' h₀)).2.2.2 _ (hF' m1)).2 _ h_le_hyp_2840 e2).2.2.1 3 _ zero_le_three matrix_linear_eq_lem_662
    exact (((E2 _ (hF' h₀)).2.2.2 _ (hF' log_sum_prod_exists_lem)).2 _ (by linarith) matrix_linear_eq_lem_8308).2.1 _ prop_fld_1940
  choose β γ hγ hβ h_ideal_mem_hyp_56 h_step_hyp_9710 using h1
  have h2 := fun i => (h_step_hyp_47926 _ (hβ i)).2
  choose convex_measure_exists_lem_240 T hT hp0 hpX hper using h2
  refine ⟨r, y, T₀.card, β, convex_measure_exists_lem_240, fun i => ⟨T i, hT i⟩, _, _, o, σ, a₀, k,
    ⟨hind, hr, h_eq_hyp_4602, hT₀, hβ, fun β' hβ' => ?_, h_finrank_le_hyp_52, fun i => ⟨hp0 i, hpX i, hper i⟩⟩, h_mem_hyp_3566, by linarith, h_step_hyp_7150, hc0,
    le_trans (Real.exp_le_exp.2 (by linarith)) hR, h_step_hyp_18782, h_step_hyp_45128,
    fun m Q hQ hm => witt_subspace_prop_lem_1006 (log_height_finrank_le_lem_62 m Q hQ hm) (by linarith), hgen, by linarith, fun _ h => h, h_step_hyp_9710⟩
  have hq := hβ'.2 I analytic_mem_lem_2
  obtain ⟨δ, hδ, hmem⟩ := h_step_hyp_50610 _ hq
  refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
    (h_step_hyp_47926 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
  rw [h_ideal_mem_hyp_56, Equiv.symm_apply_apply, ← complex_analytic_eq_lem_104 h_step_hyp_16924 hS _ hδ hq, analytic_exists_lem h_step_hyp_16924 hS (Γ.mul_mem (hγ _) hδ) hq]

end OptimalSubvarieties.MatrixLinearNs1842
