import Proofs.ComplexAnalytic.ComplexAnalyticNs108AnalyticAbsEq
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
variable {g : ℕ}

theorem complex_analytic_le_lem_44 (c₁ C c₀ : ℕ) : ∃ c : ℕ, ∀ X : ℝ, 2 ≤ X →
    3 * ((C + 3) * (X ^ (c₁ + 1)) ^ 3) ≤ X ^ c ∧ (X + X ^ c₁) ^ c₀ ≤ X ^ c := by
  refine ⟨3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀, fun X hX => ⟨?_, ?_⟩⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]

theorem exp_le_lem_650 (k m : ℕ) (V : ℝ) (hk : (k : ℝ) + 2 ≤ V) (hm : 2 * (m : ℝ) + 2 ≤ V) :
    (2 : ℝ) ^ k * 3 ≤ Real.exp V ∧ (m : ℝ) ^ 2 + 4 ≤ Real.exp V := by
  constructor
  · refine le_trans ?_ (Real.exp_le_exp.2 hk)
    rw [Real.exp_add, ← Real.exp_one_pow]
    exact mul_le_mul (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) k)
      (by linarith [Real.add_one_le_exp 2]) zero_le_three (by positivity)
  · refine le_trans ?_ (Real.exp_le_exp.2 hm)
    have h1 := Real.add_one_le_exp ((m : ℝ) + 1)
    have h2 : (0 : ℝ) ≤ m := by positivity
    rw [show 2 * (m : ℝ) + 2 = (m + 1) + (m + 1) by ring, Real.exp_add]
    nlinarith

theorem complex_analytic_eq_lem_560 : IsComplexAnalyticEqPred32 := by
  classical
  intro core_arithmetic_eq_lem_9840 _ core_arithmetic_eq_lem_7086 abs_sum_eq_lem_10 matrixLinearDef_1552 short matrix_linear_le_lem_506 ch prod_eq_lem_506 matrix_linear_le_of_matrix_lem_2 sum_ne_zero_of_abs_lem ind bp h_step_hyp_45246 lin_indep_exists_lem g c₀
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := short
  obtain ⟨c, hc⟩ := complex_analytic_le_lem_44 c₁ C c₀
  obtain ⟨_, -, CoreArithmeticNs3744⟩ := matrix_linear_le_lem_506 g
  obtain ⟨_, -, E2⟩ := matrix_linear_le_lem_506 (g + g)
  refine ⟨c, fun d e _ _ X h S Γ ρ hX log_height_finrank_log_le_lem_8 hz hS hH hcon hB h4 hO hA => ?_⟩
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := hc X hX
  have hF := lin_indep_exists_lem g _ e _ S Γ ρ hS hH hcon hB h4
  obtain ⟨r, ε, a, o, D, hr, hε, coeff_ne_zero_of_val_lem, hD, ho, hfin, hnon, hcard, hsep, log_height_finrank_le_lem_62⟩ :=
    bp d h X hX log_height_finrank_log_le_lem_8 (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := coeff_ne_zero_of_val_lem a (mem_ball_self hε) I analytic_mem_lem_2
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_le_hyp_11368 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, h_step_hyp_7150, hc0, hR, hk, h_step_hyp_45128, hgen, hrep⟩ := short _ _ e _ S Γ _ o _ (X ^ (c₁ + 1)) hS hH hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_le_hyp_11368))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (core_arithmetic_eq_lem_7086 _ _ e _ S Γ hS hcon.nonempty _ hb)
    (matrixLinearDef_1552 _ _ e _ D S Γ _ o hS hH hcon.isPreconnected hD ho)
  have h_step_hyp_39882 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have val_fld_1626 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  have h_le_hyp_12146 : (k : ℝ) + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have h_le_hyp_10942 : 2 * X + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have h_le_hyp_1582 : X + X ^ c₁ ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  generalize (C + 3) * (X ^ (c₁ + 1)) ^ 3 = V at h_le_hyp_12146 h_le_hyp_10942 h_le_hyp_1582 n1
  generalize X ^ c = W at n1 polynomial_rings_not_lem_24 ⊢
  have hV1 : 1 ≤ Real.exp V := Real.one_le_exp (by linarith)
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h_exp_le_hyp_92 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h_le_hyp_2840 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have prop_fld_1940 := (exp_le_lem_650 k 0 V h_le_hyp_12146 (by simp; linarith)).1
  obtain ⟨hπ, -, hpr, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_45246 g
  have han : ∀ j (D : Set (complexAnalyticDef_90 (g + g))), AnalyticOnNhd ℂ (complexAnalyticDef_116 j) D := fun j D => by
    obtain ⟨π, hπ⟩ := hπ j
    rw [← funext hπ]
    exact π.analyticOnNhd D
  have hd : ∀ p ∈ S, p.2.1 = complexAnalyticDef_56 fun j => complexAnalyticDef_116 j p.2.1 := fun p hp => by
    obtain ⟨v, e0⟩ := hB.1 p hp
    rw [e0, funext (core_arithmetic_eq_lem_15176 v).1]
  have hm : ∀ p ∈ S, ∀ j, complexAnalyticDef_116 j p.2.1 ∈ ArtinGaloisNs2080 g := fun p hp j => hpr j (hH p hp)
  have hact : ∀ p ∈ S, ∀ (γ : Γ) j, complexAnalyticDef_116 j (complexAnalyticDef_36 γ.1 p.2.1) = complexAnalyticDef_36 (ρ j γ) (complexAnalyticDef_116 j p.2.1) := fun p hp γ j => by
    have := ((core_arithmetic_eq_lem_15176 _).2 (hm p hp)).2.2.1 γ.1 _ (hB.2 γ)
    rw [← hd p hp] at this
    rw [this, (core_arithmetic_eq_lem_15176 _).1]
  have hE : ∀ p ∈ S, ∀ q ∈ S, ∀ κ, Eqv κ (sym p.2.1) (sym q.2.1) →
      ∀ j, Eqv κ (sym (complexAnalyticDef_116 j p.2.1)) (sym (complexAnalyticDef_116 j q.2.1)) := fun p hp q hq κ hκ =>
    ((core_arithmetic_eq_lem_15176 _).2 (hm p hp)).2.2.2 κ _ (hm q hq) (by rwa [← hd p hp, ← hd q hq])
  obtain ⟨h_poly_hyp_58, h₀⟩ := h_step_hyp_45128 0 (mem_ball_self h_step_hyp_7150.1)
  obtain ⟨ε', hε', h_step_hyp_47996⟩ := sum_ne_zero_of_abs_lem _ _ e _ S Γ _ hS hH hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have h_eq_hyp_4602 := coeff_ne_zero_of_val_lem y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : convex_measure_eq_lem_4730 r y I ∈ ball (convex_measure_eq_lem_4730 r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨h_finrank_le_hyp_52, h_step_hyp_47926⟩ := matrix_linear_le_of_matrix_lem_2 _ d e _ S Γ X r y hS hH hO h_eq_hyp_4602
  obtain ⟨T₀, hT₀, hTS, h_step_hyp_50610⟩ := hO (convex_measure_eq_lem_4730 r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, MatrixLinearNs118 S r y β ∧ β I = IsAbsEqPred26 γ (T₀.equivFin.symm i).1 ∧
      Eqv (Real.exp V) (sym (a₀.β 0)) (sym (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', matrix_linear_eq_lem_9940⟩ := h_step_hyp_47996 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_finrank_le_hyp_52 I analytic_mem_lem_2 _ (hS.schemes_curves_eq_lem_248 γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, ?_⟩
    have e2 := ((ch _ k a₀ h_step_hyp_7150).1 a' hst).2.1
    rw [hc0, e0] at e2
    have matrix_linear_eq_lem_662 := (((E2 _ (hH _ hq')).2.2.2 _ (hH _ hq)).2 3 (by norm_num) matrix_linear_eq_lem_9940).2.2.2.1 γ
    rw [← polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 γ _ (hH _ hq'), ← polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 γ _ (hH _ hq)] at matrix_linear_eq_lem_662
    have matrix_linear_eq_lem_8308 := (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.schemes_curves_eq_lem_248 γ hγ _ hq'))).2 _ h_le_hyp_2840 e2).2.2.1 3 _ zero_le_three matrix_linear_eq_lem_662
    rw [e1]
    exact (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.schemes_curves_eq_lem_248 γ hγ _ hq))).2 _ (by linarith) matrix_linear_eq_lem_8308).2.1 _ prop_fld_1940
  choose β γ hγ hβ h_ideal_mem_hyp_56 h_step_hyp_9710 using h1
  have h2 := fun i => (h_step_hyp_47926 _ (hβ i)).2
  choose convex_measure_exists_lem_240 T hT hp0 hpX hper using h2
  have hM := fun i j => prod_eq_lem_506 g (convex_measure_exists_lem_240 i) (fun u => complexAnalyticDef_116 j (β i u).1) (ρ j ⟨T i, hT i⟩)
    ((han j Set.univ).comp (analytic_eq_lem_42 (hβ i).1) (Set.mapsTo_univ _ _)) (fun u hu => hm _ ((hβ i).2 u hu) j) (hp0 i)
    (hF.four j _) fun u hu => by
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) ⟨T i, hT i⟩ j
  have hs₀ : ∀ j, sym (complexAnalyticDef_116 j (a₀.β 0)) ∈ absDef_314 g := hm _ h₀
  have hsa : ∀ v ∈ ArtinGaloisNs2080 g, ∀ δ : IsMultiplicativeSpectrumPoint g, arithmeticAction δ.1 (sym v) ∈ absDef_314 g := fun v core_arithmetic_eq_lem_15176 δ => by
    rw [← polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 δ v core_arithmetic_eq_lem_15176]
    exact ((core_arithmetic_eq_lem_9840 g).2.2.2 δ v core_arithmetic_eq_lem_15176).2.1
  have h_eq_hyp_4860 : (a₀.map (complexAnalyticDef_116 false)).IsAnalyticLtPred :=
    (((ch _ 0 a₀ h_step_hyp_7150).1 a₀ ⟨fun _ => a₀, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩).2.2 g _ (han false _)
      (hpr false)).1
  refine ⟨r, y, T₀.card, β, convex_measure_exists_lem_240, fun i => ⟨T i, hT i⟩, _, a₀.map (complexAnalyticDef_116 false), fun j => sym (complexAnalyticDef_116 j (a₀.β 0)),
    ⟨hind, hr, h_eq_hyp_4602, hT₀, hβ, fun β' hβ' => ?_, h_finrank_le_hyp_52, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => (hM i j).2.2.1, fun i j => (hM i j).2.2.2.1⟩,
    ⟨by linarith, hF, hgen, ⟨h_eq_hyp_4860, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, ⟨_, h₀, rfl⟩, rfl⟩,
      ⟨k + 1, by push_cast; linarith, fun δ hδ => ?_⟩, fun δ hδ j => ?_, fun m Q hQ h_le_hyp_11174 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I analytic_mem_lem_2
    obtain ⟨δ, hδ, hmem⟩ := h_step_hyp_50610 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (h_step_hyp_47926 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [h_ideal_mem_hyp_56, Equiv.symm_apply_apply, ← matrix_det_prod_eq_lem_48 core_arithmetic_eq_lem_9840 _ _ _ (hH _ hq), complex_analytic_mem_lem_64 core_arithmetic_eq_lem_9840 _ _ (hH _ hq)]
  · have s1 := (((ch _ k a₀ h_step_hyp_7150).1 _ hδ).2.2 g _ (han false _) (hpr false)).2
    have s2 := (ch g k _ ((ch g k _ h_eq_hyp_4860).1 _ s1).1).2.1 ((a₀.map (complexAnalyticDef_116 false)).map (complexAnalyticDef_36 (ρ false δ))) rfl rfl
      fun t ht => by
        obtain ⟨ξ, hξ⟩ := h_step_hyp_45128 t (hc0 ▸ ht)
        exact hact _ hξ δ false
    exact (abs_sum_eq_lem_10 _ Unit MatrixLinearNs42 (fun _ _ => True) k 1 _ _ _).2.1 s1
      ((abs_sum_eq_lem_10 _ Unit MatrixLinearNs42 (fun _ _ => True) k 1 _ _ (a₀.map (complexAnalyticDef_116 false))).2.2.2.1.1 s2)
  · have e2 : Eqv (2 ^ k) (sym (a₀.β a₀.c)) (sym (complexAnalyticDef_36 δ.1 (a₀.β a₀.c))) := ((ch _ k a₀ h_step_hyp_7150).1 _ hδ).2.1
    rw [hc0] at e2
    have matrix_linear_eq_lem_9940 : Eqv (2 ^ k) (sym (complexAnalyticDef_116 j (a₀.β 0))) (sym (complexAnalyticDef_116 j (complexAnalyticDef_36 δ.1 (a₀.β 0)))) :=
      hE _ h₀ _ (hS.schemes_curves_eq_lem_248 δ.1 δ.2 _ h₀) _ e2 j
    rw [hact _ h₀ δ j, polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 _ _ (hm _ h₀ j)] at matrix_linear_eq_lem_9940
    exact (((CoreArithmeticNs3744 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ h_le_hyp_2840 matrix_linear_eq_lem_9940).2.1 _
      (le_trans (by linarith) (prop_fld_1940.trans (Real.exp_le_exp.2 (by linarith))))
  · obtain ⟨ξ, hξ⟩ := h_step_hyp_45128 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨𝔥, N, a1, a2, a3⟩ := (hA _ (by linarith) _ hξ (log_height_finrank_le_lem_62 m Q hQ h_le_hyp_11174)).1
    exact ⟨_, ⟨_, hξ, rfl⟩, rfl, 𝔥, N, a1, a2, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := log_height_finrank_le_lem_62 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, hα⟩ := (hA _ hx0 _ h₀ this).2
    refine ⟨α, fun i j => ?_⟩
    rw [← polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 α _ (hm _ h₀ false)]
    exact (hα i j).trans (Real.exp_le_exp.2 polynomial_rings_not_lem_24)
  · have hI := (hβ i).2 I analytic_mem_lem_2
    have e1 : Eqv (Real.exp V) (sym (complexAnalyticDef_116 j (a₀.β 0))) (sym (complexAnalyticDef_116 j (β i I).1)) := hE _ h₀ _ hI _ (h_step_hyp_9710 i) j
    have h_step_hyp_59778 : sym (complexAnalyticDef_116 j (β i I).1) ∈ absDef_314 g := hm _ hI j
    have hp := (exp_le_lem_650 k (convex_measure_exists_lem_240 i) V h_le_hyp_12146 (by linarith [hpX i])).2
    have hp1 : (1 : ℝ) ≤ convex_measure_exists_lem_240 i := by exact_mod_cast hp0 i
    obtain ⟨f1, -, f2, -⟩ := ((CoreArithmeticNs3744 _ (hs₀ j)).2.2.2 _ h_step_hyp_59778).2 _ hV1 e1
    have h_exp_le_hyp_62 : 1 ≤ Real.exp V * Real.exp V := one_le_mul_of_one_le_of_one_le hV1 hV1
    refine ⟨?_, fun b hb => ?_⟩
    · have e2 := (((CoreArithmeticNs3744 _ h_step_hyp_59778).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ (by nlinarith) (hM i j).2.2.2.2.1).2.1 _ hp
      have matrix_linear_eq_lem_9940 := (((CoreArithmeticNs3744 _ h_step_hyp_59778).2.2.2 _ (hs₀ j)).2 _ hV1 f1).2.2.2.1 (ρ j ⟨T i, hT i⟩)
      have matrix_linear_eq_lem_662 := (((CoreArithmeticNs3744 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ h_exp_le_hyp_62 (f2 _ _ (Real.exp_pos V).le e2)).2.2.1 _ _
        (Real.exp_pos V).le matrix_linear_eq_lem_9940
      exact (((CoreArithmeticNs3744 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ (one_le_mul_of_one_le_of_one_le h_exp_le_hyp_62 hV1) matrix_linear_eq_lem_662).2.1 _ hVW
    · have e2 := (((CoreArithmeticNs3744 _ h_step_hyp_59778).2.2.2 _ hb.1).2 _ (by linarith) ((hM i j).2.2.2.2.2 b hb)).2.1 _
        (le_trans (by nlinarith [sq_nonneg ((convex_measure_exists_lem_240 i : ℝ) - 2)]) hp)
      exact (((CoreArithmeticNs3744 _ (hs₀ j)).2.2.2 _ hb.1).2 _ h_exp_le_hyp_62 (f2 _ _ (Real.exp_pos V).le e2)).2.1 _ h_exp_le_hyp_92

end MatrixLinearNs2372.ComplexAnalyticNs108
