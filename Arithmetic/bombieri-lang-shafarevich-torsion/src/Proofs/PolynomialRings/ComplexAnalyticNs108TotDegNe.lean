import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalytic
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)

theorem tot_deg_ne_zero_of_mvpoly_poly_lem_10 {d : Type} [Fintype d] (D : MvPolynomial d ℂ) (hD : D ≠ 0) :
    ∃ o : d → ℕ, (∀ i, o i ≤ D.totalDegree) ∧ eval (fun i => (o i : ℂ)) D ≠ 0 := by
  classical
  by_contra hc
  refine hD (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset D
    (fun _ => (Finset.range (D.totalDegree + 1)).image (Nat.cast : ℕ → ℂ)) (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree D i)
  · choose o ho e using fun i => Finset.mem_image.1 (hx i)
    by_contra h0
    exact hc ⟨o, fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (ho i)), by rwa [funext e]⟩

theorem polynomial_rings_le_lem_1340 (X Z : ℝ) (hX : 2 ≤ X) (IsConvexMeasureExistsPred82 : Z = X ^ 3 + X + 8) :
    2 * X + 3 ≤ Z ∧ 2 * Z + 1 ≤ X ^ 14 ∧ X * (2 * Z + 2) + 3 ≤ X ^ 9 ∧ 2 * (X + 1) ^ 2 ≤ X ^ 5 ∧ X ^ 9 ≤ X ^ 14 := by
  have d : ∀ n : ℕ, 2 * X ^ n ≤ X ^ (n + 1) := fun n => by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_right hX (by positivity)
  have d1 := d 1; have d2 := d 2; have d3 := d 3; have core_arithmetic_le_lem_3474 := d 4; have combinatorics_graph_eq_lem_3330 := d 5; have matrix_eq_zero_lem_198 := d 6
  have h_eq_hyp_9174 := d 7; have h_step_hyp_39832 := d 8
  have e : X ^ 9 ≤ X ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
  norm_num at d1 d2 d3 core_arithmetic_le_lem_3474 combinatorics_graph_eq_lem_3330 matrix_eq_zero_lem_198 h_eq_hyp_9174 h_step_hyp_39832
  have h7 : 2 * Z + 2 ≤ X ^ 7 := by linarith
  have h_dvd_hyp_98 : X * (2 * Z + 2) ≤ X ^ 8 := by
    rw [pow_succ' X 7]; exact mul_le_mul_of_nonneg_left h7 (by linarith)
  refine ⟨by linarith, by linarith, by linarith, ?_, e⟩
  rw [add_sq]
  linarith

theorem artinGaloisDef_4 : IsComplexAnalyticEqPred118 := by
  classical
  intro matrix_linear_eq_lem_10600 sep res mvpoly_poly_exp_ne_zero_lem
  refine ⟨14, fun d _ h X hX hS h0 hz => ?_⟩
  obtain ⟨a, ε, hε, ha, coeff_ne_zero_of_val_lem⟩ := mvpoly_poly_exp_ne_zero_lem d h X hX hS h0
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z, Z = X ^ 3 + X + 8 := ⟨_, rfl⟩
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := polynomial_rings_le_lem_1340 X Z hX IsConvexMeasureExistsPred82
  obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ : ∃ q : ℕ, Real.exp (X ^ 3 + 7) ≤ q ∧ (q : ℝ) ≤ Real.exp (X ^ 3 + 8) := by
    refine ⟨⌈Real.exp (X ^ 3 + 7)⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans ?_⟩
    have h1 : 1 ≤ Real.exp (X ^ 3 + 7) := Real.one_le_exp (by positivity)
    rw [show X ^ 3 + 8 = X ^ 3 + 7 + 1 by ring, Real.exp_add _ 1]
    nlinarith [Real.add_one_le_exp 1]
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := (Real.exp_pos _).trans_le polynomial_rings_eq_lem_774
  have matrix_linear_lt_lem_254 : 0 < q := by exact_mod_cast polynomial_rings_eq_lem_1442
  have h_ne_zero_hyp_136 : (q : ℂ) ≠ 0 := by exact_mod_cast matrix_linear_lt_lem_254.ne'
  have h_exp_le_hyp_120 : (q : ℝ) ≤ Real.exp Z := norm_le_lem_540.trans (Real.exp_le_exp.2 (by linarith))
  have val_fld_588 : 1 ≤ Real.exp Z := Real.one_le_exp (by linarith)
  have hr : 0 < Real.exp (2 * Real.pi) / q := by positivity
  have h_mem_hyp_3566 : ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ u ∈ MatrixLinearNs4,
      eval (convex_measure_eq_lem_4730 (Real.exp (2 * Real.pi) / q) y u) (mvpolyPolyMvpolyDef_446 h) ≠ 0 := by
    intro y hy u hu
    refine coeff_ne_zero_of_val_lem y hy _ (mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)) ?_
    have hu' : 0 < u.im := hu
    have e1 : ‖ex u‖ ≤ 1 := by
      unfold ex
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp
      positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine (mul_le_of_le_one_right hr.le e1).trans ?_
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_774 (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [Real.pi_lt_d2])
  let A : Option d → ℤ := fun i => i.elim 1 fun j => a j * q
  have hb : convex_measure_eq_lem_4730 (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I = fun i => (A i : ℂ) / q := by
    funext i
    rcases i with _ | i
    · change ((Real.exp (2 * Real.pi) / q : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * I) = ((1 : ℤ) : ℂ) / q
      rw [mul_assoc, I_mul_I]
      push_cast
      rw [div_mul_eq_mul_div, ← Complex.exp_add]
      simp
    · change (a i : ℂ) = ((a i * q : ℤ) : ℂ) / q
      push_cast
      rw [mul_div_cancel_right₀ _ h_ne_zero_hyp_136]
  have hA : ∀ i, |(A i : ℝ)| ≤ Real.exp Z := by
    rintro (_ | i)
    · simpa [A] using val_fld_588
    · change |((a i * q : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_pos polynomial_rings_eq_lem_1442, IsConvexMeasureExistsPred82, show X ^ 3 + X + 8 = X + (X ^ 3 + 8) by ring, Real.exp_add]
      exact mul_le_mul ((ha i).trans (by linarith [Real.add_one_le_exp X])) norm_le_lem_540 polynomial_rings_eq_lem_1442.le (Real.exp_pos _).le
  have polynomial_rings_eq_lem_496 := h_mem_hyp_3566 _ (mem_ball_self hε) I (by simp [MatrixLinearNs4])
  obtain ⟨hfin, D, hD0, h_le_hyp_4568, hD⟩ := matrix_linear_eq_lem_10600 _ _ _ polynomial_rings_eq_lem_496
  have IsPolyCoeffNatDegLePred6 : ((mvpolyPolyMvpolyDef_446 h).totalDegree : ℝ) ≤ X :=
    le_trans (Nat.cast_le.2 (Finset.sup_mono (MvPolynomial.support_map_subset _ _))) hS.1
  obtain ⟨o, ho, h_le_hyp_14478⟩ := tot_deg_ne_zero_of_mvpoly_poly_lem_10 D hD0
  have h_step_hyp_36296 : ∀ i, (o i : ℝ) ≤ Real.exp Z := by
    intro i
    have a1 : (o i : ℝ) ≤ 4 * (((mvpolyPolyMvpolyDef_446 h).totalDegree : ℝ) + 1) ^ 2 := by exact_mod_cast (ho i).trans h_le_hyp_4568
    refine a1.trans (le_trans ?_ (Real.exp_le_exp.2 n1))
    rw [add_comm (2 * X), Real.exp_add, two_mul, Real.exp_add, ← sq]
    exact mul_le_mul (by linarith [Real.add_one_le_exp 3])
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp X]) 2) (by positivity) (by positivity)
  refine ⟨_, ε, _, fun i => (o i : ℂ), D, hr, hε, h_mem_hyp_3566, hD, h_le_hyp_14478, (hfin _).1, ?_,
    le_trans (Nat.cast_le.2 (hfin _).2) IsPolyCoeffNatDegLePred6, ?_, fun m Q hQ hm => ?_⟩
  · refine Set.nonempty_of_ncard_ne_zero (lt_of_lt_of_le ?_ (hD _ h_le_hyp_14478 (Pi.single none 1))).ne'
    refine (Set.ncard_pos (hfin _).1).2 ⟨-convex_measure_eq_lem_4730 (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I none, ?_⟩
    obtain ⟨h', rfl⟩ := hz
    simp [polynomial_rings_eq_lem_776, mvpolyPolyMvpolyDef_446]
  · obtain ⟨f, hf1, hf2, h_step_hyp_44570⟩ := res _ h X Z q A (fun i => o i) hS matrix_linear_lt_lem_254 h_exp_le_hyp_120 fun i => ⟨hA i, by simpa using h_step_hyp_36296 i⟩
    simp only [Int.cast_natCast, ← hb] at h_step_hyp_44570
    have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
      rintro rfl
      have := h_step_hyp_44570 0
      rw [map_zero, zero_smul, add_zero] at this
      exact mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_136) polynomial_rings_eq_lem_496 this.symm
    have hs := sep (Polynomial.X * f) (f.natDegree + 1) _ (mul_ne_zero Polynomial.X_ne_zero core_arithmetic_eq_zero_lem_46)
      (Polynomial.natDegree_X_mul core_arithmetic_eq_zero_lem_46).le (fun i => by
        rcases i with _ | i
        · simpa using (Real.exp_pos (X * (2 * Z + 2))).le
        · rw [Polynomial.coeff_X_mul]; exact hf2 i)
    have hH : 1 ≤ Real.exp (X * (2 * Z + 2)) := Real.one_le_exp (by nlinarith)
    have h4 : 4 * Real.exp (X * (2 * Z + 2)) ≤ Real.exp (X ^ 9) := by
      refine le_trans ?_ (Real.exp_le_exp.2 convexMeasureDef_106)
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 3]) (Real.exp_pos _).le
    have h5 : (4 * Real.exp (X * (2 * Z + 2))) ^ (2 * (f.natDegree + 1) ^ 2) ≤ Real.exp (X ^ 14) := by
      refine (pow_le_pow_left₀ (by positivity) h4 _).trans ?_
      rw [← Real.exp_nat_mul, show X ^ 14 = X ^ 5 * X ^ 9 by ring]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_trans ?_ polynomial_rings_le_lem_1608) (by positivity))
      push_cast
      gcongr
    have core_arithmetic_eq_lem_23628 : ∀ α β : ℂ, Polynomial.aeval α (Polynomial.X * f) = 0 → Polynomial.aeval β (Polynomial.X * f) = 0 →
        α ≠ β → Real.exp (-X ^ 14) ≤ ‖α - β‖ := by
      intro α β h1 h2 h3
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      exact ((hs α h1).2 β h2 h3).trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))
    have h7 : ∀ p ∈ polynomial_rings_eq_lem_776 (mvpolyPolyMvpolyDef_446 h) (convex_measure_eq_lem_4730 (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I) (fun i => (o i : ℂ)),
        Polynomial.aeval p (Polynomial.X * f) = 0 := by
      intro p hp
      rw [map_mul, h_step_hyp_44570, show eval _ (mvpolyPolyMvpolyDef_446 h) = 0 from hp, mul_zero, mul_zero]
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)), fun p hp => ⟨?_, ?_⟩,
      fun p hp p' hp' => core_arithmetic_eq_lem_23628 p p' (h7 p hp) (h7 p' hp')⟩
    · have := core_arithmetic_eq_lem_23628 p 0 (h7 p hp) (by simp) (by
        rintro rfl
        exact polynomial_rings_eq_lem_496 (by simpa [polynomial_rings_eq_lem_776] using hp))
      rwa [sub_zero] at this
    · rw [Real.exp_neg, one_div, inv_inv]
      exact (hs p (h7 p hp)).1.trans (le_trans (by linarith) (h4.trans (Real.exp_le_exp.2 polynomial_rings_le_lem_1756)))
  · have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast hQ
    have h_ne_zero_hyp_1238 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    have h_le_hyp_11174 : (m : ℝ) ≤ Q := by exact_mod_cast hm
    have h2 : Real.exp Z * Real.exp   Z * 2 ≤ Real.exp (X ^ 14) := by
      refine le_trans ?_ (Real.exp_le_exp.2 polynomial_rings_not_lem_24)
      rw [Real.exp_add, two_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (by positivity)
    have h3 : Real.exp Z ≤ Real.exp   Z * Real.exp Z := le_mul_of_one_le_right (by positivity) val_fld_588
    refine ⟨q * Q, fun i => A i *     Q + q * o i * m, by positivity, ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [Real.exp_add, Real.exp_log  h_ne_zero_hyp_604]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_604.le
    · rw [Real.exp_add, Real.exp_log  h_ne_zero_hyp_604]
      push_cast
      refine (abs_add_le _ _).trans   ?_
      rw [abs_mul, abs_of_pos h_ne_zero_hyp_604, abs_of_nonneg (a := (q : ℝ) * o i * m) (by positivity)]
      have a1 := mul_le_mul_of_nonneg_right ((hA i).trans h3) h_ne_zero_hyp_604.le
      have a2 : (q : ℝ) * o i * m     ≤ Real.exp Z * Real.exp Z * Q :=
        mul_le_mul (mul_le_mul h_exp_le_hyp_120 (h_step_hyp_36296 i) (by positivity) (by positivity)) h_le_hyp_11174 (by positivity) (by positivity)
      have a3 := mul_le_mul_of_nonneg_right h2 h_ne_zero_hyp_604.le
      linarith
    · rw [hb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp

end MatrixLinearNs2372.ComplexAnalyticNs108
