import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalytic

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Metric

namespace PolynomialRingsNs702

variable {d : Type}

def matrixLinearDef_666 (m : Option d →₀ ℕ) : d →₀ ℕ := Finsupp.comapDomain some m (Option.some_injective d).injOn

theorem mvpoly_poly_supp_mem_lem_84 (m : Option d →₀ ℕ) (i : d) : matrixLinearDef_666 m i = m (some i) := by
  simp [matrixLinearDef_666, Finsupp.comapDomain_apply]

theorem mvpoly_poly_supp_mem_lem_64 [Fintype d] (p : MvPolynomial d ℤ) (x : d → ℂ) :
    MvPolynomial.eval x (mvpolyPolyMvpolyDef_446 p) = ∑ m ∈ p.support, ((p.coeff m : ℤ) : ℂ) * ∏ i, x i ^ m i := by
  rw [mvpolyPolyMvpolyDef_446, MvPolynomial.eval_eq', MvPolynomial.support_map_of_injective _ (RingHom.injective_int _)]
  simp [MvPolynomial.coeff_map]

theorem mvpoly_poly_eq_lem_460 [Fintype d] (p : MvPolynomial d ℤ) (a : d → ℤ) :
    MvPolynomial.eval (fun i => (a i : ℂ)) (mvpolyPolyMvpolyDef_446 p) = ((MvPolynomial.eval a p : ℤ) : ℂ) := by
  rw [mvpoly_poly_supp_mem_lem_64, MvPolynomial.eval_eq']
  push_cast
  rfl

theorem mvpoly_poly_exp_ne_zero_lem [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ) (hX : 2 ≤ X) (hS : PolynomialRingsNs10 X h) (h0 : h ≠ 0) :
    ∃ (a : d → ℤ) (ε : ℝ), 0 < ε ∧ (∀ i, |(a i : ℝ)| ≤ X) ∧ ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ z : ℂ, z ≠ 0 →
      ‖z‖ ≤ Real.exp (-X ^ 3) → MvPolynomial.eval (fun i => Option.elim i z y) (mvpolyPolyMvpolyDef_446 h) ≠ 0 := by
  classical
  obtain ⟨IsPolyCoeffNatDegLePred6, hsum⟩ := hS
  set S := h.support with h_step_hyp_43226
  have hSn : S.Nonempty := Finset.nonempty_iff_ne_empty.2 (fun e => h0 (MvPolynomial.support_eq_empty.1 e))
  set linear_recurrence_eq_lem_476 := S.inf' hSn (fun m => m none) with core_arithmetic_exists_lem_758
  obtain ⟨m0, h_step_hyp_48126, hm0⟩ := Finset.exists_mem_eq_inf' hSn (fun m => m none)
  set S0 := S.filter (fun m => m none = linear_recurrence_eq_lem_476) with hS0
  have h_mem_hyp_910 : m0 ∈ S0 := Finset.mem_filter.2 ⟨h_step_hyp_48126, hm0.symm⟩
  set J : MvPolynomial d ℤ := ∑ m ∈ S0, MvPolynomial.monomial (matrixLinearDef_666 m) (h.coeff m) with matrix_eq_zero_lem_168
  have h_mem_hyp_1976 : ∀ m ∈ S0, ∀ m' ∈ S0, matrixLinearDef_666 m = matrixLinearDef_666 m' → m = m' := by
    intro m hm m' hm' e
    ext i
    cases i with
    | none => rw [(Finset.mem_filter.1 hm).2, (Finset.mem_filter.1 hm').2]
    | some i =>
      have := DFunLike.congr_fun e i
      rwa [mvpoly_poly_supp_mem_lem_84, mvpoly_poly_supp_mem_lem_84] at this
  have h_mem_hyp_1720 : J.coeff (matrixLinearDef_666 m0) = h.coeff m0 := by
    rw [matrix_eq_zero_lem_168, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single m0]
    · simp
    · intro m hm coeff_ne_zero_of_val_lem
      rw [if_neg]
      intro e
      exact coeff_ne_zero_of_val_lem (h_mem_hyp_1976 m hm m0 h_mem_hyp_910 e)
    · intro hn
      exact absurd h_mem_hyp_910 hn
  have h_lt_hyp_1466 : J ≠ 0 := by
    intro e
    have k := h_mem_hyp_1720
    rw [e, MvPolynomial.coeff_zero] at k
    exact (MvPolynomial.mem_support_iff.1 h_step_hyp_48126) k.symm
  set N := ⌊X⌋₊ with hN
  have h_le_hyp_7720 : h.totalDegree ≤ N := Nat.le_floor IsPolyCoeffNatDegLePred6
  have h_deg_hyp_10 : ∀ m ∈ S, ∑ i : d, m (some i) ≤ N := by
    intro m hm
    have k := MvPolynomial.le_totalDegree hm
    have linear_recurrence_eq_lem_500 : ∑ i : d, m (some i) ≤ m.sum fun _ e => e := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option]
      omega
    exact linear_recurrence_eq_lem_500.trans ((le_of_eq_of_le (by rfl) k).trans h_le_hyp_7720)
  have h_deg_lt_hyp_4 : ∀ i, J.degreeOf i < ((Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ)).card := by
    intro i
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Nat.lt_succ_iff]
    rw [MvPolynomial.degreeOf_le_iff]
    intro s hs
    have det_eq_lem_132 := MvPolynomial.support_sum hs
    rw [Finset.mem_biUnion] at det_eq_lem_132
    obtain ⟨m, hm, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := det_eq_lem_132
    have := MvPolynomial.support_monomial_subset polynomial_rings_eq_of_mvpoly_poly_lem_560
    rw [Finset.mem_singleton] at this
    subst this
    rw [mvpoly_poly_supp_mem_lem_84]
    have k := h_deg_hyp_10 m (Finset.mem_filter.1 hm).1
    exact (Finset.single_le_sum (f := fun i : d => m (some i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans k
  obtain ⟨a, ha, h_eq_hyp_1068⟩ : ∃ a : d → ℤ, (∀ i, a i ∈ (Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ)) ∧
      MvPolynomial.eval a J ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h_lt_hyp_1466 (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset J _ h_deg_lt_hyp_4 hc)
  have h_lt_hyp_2120 : ∀ i, |(a i : ℝ)| ≤ X := by
    intro i
    obtain ⟨n, hn, e⟩ := Finset.mem_image.1 (ha i)
    rw [← e, Finset.mem_range] at *
    have : (n : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 hn
    push_cast
    rw [abs_of_nonneg (by positivity)]
    exact this.trans (Nat.floor_le (by linarith))
  set artinGaloisDef_152 : d → ℂ := fun i => (a i : ℂ) with matrix_linear_eq_lem_13314
  have h_mvpoly_poly_le_hyp_4 : 1 ≤ ‖MvPolynomial.eval artinGaloisDef_152 (mvpolyPolyMvpolyDef_446 J)‖ := by
    rw [matrix_linear_eq_lem_13314, mvpoly_poly_eq_lem_460, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs h_eq_hyp_1068
  have hcont : Continuous fun y : d → ℂ => MvPolynomial.eval y (mvpolyPolyMvpolyDef_446 J) := MvPolynomial.continuous_eval _
  obtain ⟨δ, hδ, prop_fld_1140⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := artinGaloisDef_152)) (1 / 2) (by norm_num)
  refine ⟨a, min δ 1, lt_min hδ one_pos, h_lt_hyp_2120, fun y hy z h_step_hyp_21172 hz => ?_⟩
  have h_lt_hyp_374 : dist y artinGaloisDef_152 < δ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy1 : dist y artinGaloisDef_152 < 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have h_mvpoly_poly_le_hyp_6 : 1 / 2 ≤ ‖MvPolynomial.eval y (mvpolyPolyMvpolyDef_446 J)‖ := by
    have k := prop_fld_1140 h_lt_hyp_374
    rw [dist_eq_norm] at k
    have linear_recurrence_eq_lem_500 := norm_sub_norm_le (MvPolynomial.eval artinGaloisDef_152 (mvpolyPolyMvpolyDef_446 J)) (MvPolynomial.eval y (mvpolyPolyMvpolyDef_446 J))
    rw [norm_sub_rev] at linear_recurrence_eq_lem_500
    linarith
  have hyb : ∀ i, ‖y i‖ ≤ Real.exp X := by
    intro i
    have linear_recurrence_eq_lem_486 : ‖y i - artinGaloisDef_152 i‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm (y - artinGaloisDef_152) i) (by rwa [← dist_eq_norm])
    have linear_recurrence_eq_lem_500 : ‖artinGaloisDef_152 i‖ ≤ X := by
      rw [matrix_linear_eq_lem_13314]
      simp only [Complex.norm_intCast]
      exact h_lt_hyp_2120 i
    have linear_recurrence_eq_lem_320 : ‖y i‖ ≤ ‖y i - artinGaloisDef_152 i‖ + ‖artinGaloisDef_152 i‖ := by
      have := norm_add_le (y i - artinGaloisDef_152 i) (artinGaloisDef_152 i)
      rwa [sub_add_cancel] at this
    have linear_recurrence_eq_lem_844 := Real.add_one_le_exp X
    linarith
  have matrix_linear_eq_lem_13028 : ‖z‖ ≤ 1 := hz.trans (by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ X ^ 3 := pow_nonneg (by linarith) 3
    linarith)
  set F : (Option d →₀ ℕ) → ℂ := fun m => ((h.coeff m : ℤ) : ℂ) * (z ^ m none * ∏ i, y i ^ m (some i)) with hF
  have val_fld_2826 : MvPolynomial.eval (fun i => Option.elim i z y) (mvpolyPolyMvpolyDef_446 h) = ∑ m ∈ S, F m := by
    rw [mvpoly_poly_supp_mem_lem_64]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hF, Fintype.prod_option]
    simp
  have h_step_hyp_48280 : MvPolynomial.eval y (mvpolyPolyMvpolyDef_446 J) = ∑ m ∈ S0, ((h.coeff m : ℤ) : ℂ) * ∏ i, y i ^ m (some i) := by
    rw [matrix_eq_zero_lem_168, mvpolyPolyMvpolyDef_446, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [mvpoly_poly_supp_mem_lem_84]
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun m => m none = linear_recurrence_eq_lem_476) F).symm
  set T := ∑ m ∈ S.filter (fun m => ¬ m none = linear_recurrence_eq_lem_476), F m with hT
  have hE : MvPolynomial.eval (fun i => Option.elim i z y) (mvpolyPolyMvpolyDef_446 h) = z ^ linear_recurrence_eq_lem_476 * MvPolynomial.eval y (mvpolyPolyMvpolyDef_446 J) + T := by
    rw [val_fld_2826, hsplit, h_step_hyp_48280, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [hF]
    rw [(Finset.mem_filter.1 hm).2]
    ring
  set B : ℝ := Real.exp X ^ N with hB
  have hB1 : 1 ≤ B := one_le_pow₀ (Real.one_le_exp (by linarith))
  have hT : ‖T‖ ≤ ‖z‖ ^ (linear_recurrence_eq_lem_476 + 1) * B * Real.exp X := by
    rw [hT]
    refine (norm_sum_le _ _).trans ?_
    have k : ∀ m ∈ S.filter (fun m => ¬ m none = linear_recurrence_eq_lem_476), ‖F m‖ ≤ |((h.coeff m : ℤ) : ℝ)| * (‖z‖ ^ (linear_recurrence_eq_lem_476 + 1) * B) := by
      intro m hm
      obtain ⟨h_le_hyp_5492, coeff_ne_zero_of_val_lem⟩ := Finset.mem_filter.1 hm
      have IsSumExistsPred28 : linear_recurrence_eq_lem_476 ≤ m none := Finset.inf'_le _ h_le_hyp_5492
      have hgt : linear_recurrence_eq_lem_476 + 1 ≤ m none := by omega
      rw [hF, norm_mul, norm_mul, norm_pow, norm_prod, Complex.norm_intCast]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) matrix_linear_eq_lem_13028 hgt) ?_ (by positivity) (by positivity)
      calc ∏ i, ‖y i ^ m (some i)‖ = ∏ i, ‖y i‖ ^ m (some i) := by simp [norm_pow]
        _ ≤ ∏ i, Real.exp X ^ m (some i) := by
          gcongr with i
          exact hyb i
        _ = Real.exp X ^ ∑ i, m (some i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ B := pow_le_pow_right₀ (Real.one_le_exp (by linarith)) (h_deg_hyp_10 m h_le_hyp_5492)
    refine (Finset.sum_le_sum k).trans ?_
    rw [← Finset.sum_mul]
    have linear_recurrence_eq_lem_500 : ∑ m ∈ S.filter (fun m => ¬ m none = linear_recurrence_eq_lem_476), |((h.coeff m : ℤ) : ℝ)| ≤ Real.exp X :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans hsum
    calc (∑ m ∈ S.filter (fun m => ¬ m none = linear_recurrence_eq_lem_476), |((h.coeff m : ℤ) : ℝ)|) * (‖z‖ ^ (linear_recurrence_eq_lem_476 + 1) * B)
        ≤ Real.exp X * (‖z‖ ^ (linear_recurrence_eq_lem_476 + 1) * B) := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_500 (by positivity)
      _ = ‖z‖ ^ (linear_recurrence_eq_lem_476 + 1) * B * Real.exp X := by ring
  have h_step_hyp_47216 : ‖z‖ * B * Real.exp X < 1 / 2 := by
    have linear_recurrence_eq_lem_486 : B ≤ Real.exp (X * X) := by
      rw [hB, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
      nlinarith
    have linear_recurrence_eq_lem_500 : ‖z‖ * B * Real.exp X ≤ Real.exp (-X ^ 3) * Real.exp (X * X) * Real.exp X :=
      mul_le_mul_of_nonneg_right (mul_le_mul hz linear_recurrence_eq_lem_486 (by positivity) (by positivity)) (by positivity)
    have linear_recurrence_eq_lem_320 : Real.exp (-X ^ 3) * Real.exp (X * X) * Real.exp X ≤ Real.exp (-2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [sq_nonneg X, mul_nonneg (by linarith : (0 : ℝ) ≤ X - 2) (by positivity : (0 : ℝ) ≤ X ^ 2 + X + 1)]
    have linear_recurrence_eq_lem_844 : Real.exp (-2) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    linarith
  rw [hE]
  intro e
  have linear_recurrence_eq_lem_486 : ‖z ^ linear_recurrence_eq_lem_476 * MvPolynomial.eval y (mvpolyPolyMvpolyDef_446 J)‖ = ‖T‖ := by
    rw [eq_neg_of_add_eq_zero_left e, norm_neg]
  rw [norm_mul, norm_pow] at linear_recurrence_eq_lem_486
  have h_norm_lt_hyp_2 : 0 < ‖z‖ ^ linear_recurrence_eq_lem_476 := pow_pos (norm_pos_iff.2 h_step_hyp_21172) _
  have linear_recurrence_eq_lem_500 : ‖z‖ ^ linear_recurrence_eq_lem_476 * (1 / 2) ≤ ‖z‖ ^ linear_recurrence_eq_lem_476 * ‖MvPolynomial.eval y (mvpolyPolyMvpolyDef_446 J)‖ :=
    mul_le_mul_of_nonneg_left h_mvpoly_poly_le_hyp_6 h_norm_lt_hyp_2.le
  have linear_recurrence_eq_lem_320 : ‖z‖ ^ (linear_recurrence_eq_lem_476 + 1) * B * Real.exp X = ‖z‖ ^ linear_recurrence_eq_lem_476 * (‖z‖ * B * Real.exp X) := by ring
  have linear_recurrence_eq_lem_844 : ‖z‖ ^ linear_recurrence_eq_lem_476 * (‖z‖ * B * Real.exp X) < ‖z‖ ^ linear_recurrence_eq_lem_476 * (1 / 2) := mul_lt_mul_of_pos_left h_step_hyp_47216 h_norm_lt_hyp_2
  linarith


end PolynomialRingsNs702

theorem polynomial_rings_eq_lem_5768 : MvpolyPolyExpStruct8 := fun d _ h X hX hS h0 => PolynomialRingsNs702.mvpoly_poly_exp_ne_zero_lem h X hX hS h0

end MatrixLinearNs2372.ComplexAnalyticNs108
