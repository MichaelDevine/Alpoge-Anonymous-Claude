import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.MatrixLinearNs1640AbelianHeightsPred24

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640

open Polynomial IntermediateField

noncomputable section

namespace WittSubspaceNs576

theorem artin_galois_lt_lem_928 : IsLogLePred50 := by
  intro N hN
  have hx : (0 : ℝ) < 6 * (N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h1 : Real.log ((6 * (N : ℝ)) ^ ((1 : ℝ) / 180)) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 180) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

theorem witt_subspace_le_lem_930 {F : Type} [Field F] [CharZero F] (x : F) : 0 ≤ affineHeight x := by
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with hx
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_rfl

theorem deg_ne_zero_lem_2 {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (E : WeierstrassCurve F)
    [E.IsElliptic] : ∃ (l : F) (ConvexMeasureNs1758 : WeierstrassCurve.VariableChange F), ConvexMeasureNs1758 • E = CoreArithmeticNs2748 l := by
  have h_poly_hyp_102 : (X ^ 3 + Polynomial.C ((E.a₁ ^ 2 + 4 * E.a₂) / 4) * X ^ 2 +
      Polynomial.C ((2 * E.a₄ + E.a₁ * E.a₃) / 2) * X +
      Polynomial.C ((E.a₃ ^ 2 + 4 * E.a₆) / 4) : F[X]).degree = 3 := by compute_degree!
  obtain ⟨e1, he1⟩ := IsAlgClosed.exists_root _ (by rw [h_poly_hyp_102]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at he1
  have has_deriv_eq_lem_62 : (X ^ 2 + Polynomial.C ((E.a₁ ^ 2 + 4 * E.a₂) / 4 + e1) * X +
      Polynomial.C ((2 * E.a₄ + E.a₁ * E.a₃) / 2 + (E.a₁ ^ 2 + 4 * E.a₂) / 4 * e1 + e1 ^ 2) :
      F[X]).degree = 2 := by compute_degree!
  obtain ⟨e2, matrix_linear_eq_lem_6442⟩ := IsAlgClosed.exists_root _ (by rw [has_deriv_eq_lem_62]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at matrix_linear_eq_lem_6442
  obtain ⟨matrix_linear_eq_lem_9940, h_eq_hyp_1590⟩ : ∃ matrix_linear_eq_lem_9940 : F, matrix_linear_eq_lem_9940 = -((E.a₁ ^ 2 + 4 * E.a₂) / 4) - e1 - e2 := ⟨_, rfl⟩
  have matrix_linear_eq_lem_2406 : E.a₂ = -(e1 + e2 + matrix_linear_eq_lem_9940) - E.a₁ ^ 2 / 4 := by rw [h_eq_hyp_1590]; ring
  have ha4 : E.a₄ = (e1 * e2 + e1 * matrix_linear_eq_lem_9940 + e2 * matrix_linear_eq_lem_9940) - E.a₁ * E.a₃ / 2 := by
    rw [h_eq_hyp_1590]; linear_combination matrix_linear_eq_lem_6442
  have h_step_hyp_38414 : E.a₆ = -(e1 * e2 * matrix_linear_eq_lem_9940) - E.a₃ ^ 2 / 4 := by
    rw [h_eq_hyp_1590]; linear_combination he1 - e1 * matrix_linear_eq_lem_6442
  have hΔ : E.Δ = 16 * ((e1 - e2) * (e1 - matrix_linear_eq_lem_9940) * (e2 - matrix_linear_eq_lem_9940)) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, matrix_linear_eq_lem_2406, ha4, h_step_hyp_38414]
    ring
  have h_le_hyp_10234 : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  have h12 : e2 - e1 ≠ 0 := by
    intro h
    apply h_le_hyp_10234
    rw [hΔ, show e1 - e2 = -(e2 - e1) by ring, h]
    ring
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (e2 - e1) (by norm_num : 0 < 2)
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply h12
    rw [← hu]
    ring
  have h_step_hyp_54484 : e2 = u ^ 2 + e1 := by rw [hu]; ring
  subst h_step_hyp_54484
  refine ⟨(matrix_linear_eq_lem_9940 - e1) / u ^ 2, ⟨Units.mk0 u hu0, e1, -E.a₁ / 2, -(E.a₃ + e1 * E.a₁) / 2⟩, ?_⟩
  ext
  · simp only [WeierstrassCurve.variableChange_a₁, CoreArithmeticNs2748]
    ring
  · simp only [WeierstrassCurve.variableChange_a₂, CoreArithmeticNs2748, polynomial_rings_le_lem_2, Units.val_inv_eq_inv_val,
      Units.val_mk0, matrix_linear_eq_lem_2406]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₃, CoreArithmeticNs2748]
    ring
  · simp only [WeierstrassCurve.variableChange_a₄, CoreArithmeticNs2748, Units.val_inv_eq_inv_val,
      Units.val_mk0, matrix_linear_eq_lem_2406, ha4]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₆, CoreArithmeticNs2748, Units.val_inv_eq_inv_val,
      Units.val_mk0, matrix_linear_eq_lem_2406, ha4, h_step_hyp_38414]
    field_simp
    ring

theorem polynomial_rings_iff_lem_452 (d N : ℕ) (hl hj : ℝ) (hd : 1 ≤ d) (hj0 : 0 ≤ hj) (h1 : hl ≤ hj + 10)
    (hN : N ≤ logDef_20 d hl N ^ 90) :
    (N : ℝ) ≤ 10 ^ 1800 * ((d : ℝ) * (1 + hj)) ^ (180 : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set X : ℝ := (d : ℝ) * (1 + hj) with h_step_hyp_53260
  have h_step_hyp_19662 : (d : ℝ) ≤ X := by rw [h_step_hyp_53260]; nlinarith
  have hX : 1 ≤ X := le_trans hd' h_step_hyp_19662
  rw [show (180 : ℝ) = ((180 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rcases Nat.eq_zero_or_pos N with rfl | h_le_hyp_1950
  · simp; positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_le_hyp_1950
  set u : ℝ := (N : ℝ) ^ ((1 : ℝ) / 180) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hN1 (by norm_num)
  have h_step_hyp_7076 : u ^ 180 = N := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have diff_on_diff_exists_lem_8 : Real.log (6 * (N : ℝ)) ≤ 1080 * u := by
    have hx : (0 : ℝ) < 6 * (N : ℝ) := by linarith
    have a1 : Real.log ((6 * (N : ℝ)) ^ ((1 : ℝ) / 180)) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 180) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
    rw [Real.log_rpow hx, Real.mul_rpow (by norm_num) (by linarith)] at a1
    have a2 : (6 : ℝ) ^ ((1 : ℝ) / 180) ≤ 6 := by
      calc (6 : ℝ) ^ ((1 : ℝ) / 180) ≤ (6 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have a3 : (6 : ℝ) ^ ((1 : ℝ) / 180) * u ≤ 6 * u := by nlinarith
    linarith
  set A : ℝ := 36000 * (d : ℝ) * (3 * hl + 26 * Real.log (6 * (N : ℝ))) with hA
  have h_det_hyp_82 : 1 ≤ X * u := by nlinarith
  have h_eq_hyp_76 : A ≤ 1011960000 * (X * u) := by
    have mvpoly_poly_eq_lem_1986 : 3 * hl + 26 * Real.log (6 * (N : ℝ)) ≤ 30 * (1 + hj) + 28080 * u := by linarith
    have polynomial_rings_eq_lem_4406 : A ≤ 36000 * (d : ℝ) * (30 * (1 + hj) + 28080 * u) := by
      rw [hA]; exact mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 (by positivity)
    have polynomial_rings_eq_lem_3516 : (d : ℝ) * u ≤ X * u := by nlinarith
    have polynomial_rings_exists_lem_690 : X ≤ X * u := by nlinarith
    have core_arithmetic_le_lem_4402 : 36000 * (d : ℝ) * (30 * (1 + hj) + 28080 * u) = 1080000 * X + 1010880000 * ((d : ℝ) * u) := by
      rw [h_step_hyp_53260]; ring
    linarith
  have hell : ((logDef_20 d hl N : ℕ) : ℝ) ≤ 10 ^ 10 * (X * u) := by
    have : ((logDef_20 d hl N : ℕ) : ℝ) ≤ max A 0 + 1 := by
      unfold logDef_20
      rcases le_total 0 A with h0 | h0
      · rw [max_eq_left h0]; exact (Nat.ceil_lt_add_one h0).le
      · rw [max_eq_right h0, Nat.ceil_eq_zero.mpr h0]; simp
    have c1 : max A 0 ≤ 1011960000 * (X * u) := max_le h_eq_hyp_76 (by positivity)
    nlinarith
  have log_le_fld_16 : (N : ℝ) ≤ ((logDef_20 d hl N : ℕ) : ℝ) ^ 90 := by exact_mod_cast hN
  have h2 : u ^ 180 ≤ (10 ^ 10 * (X * u)) ^ 90 := by
    rw [h_step_hyp_7076]; exact le_trans log_le_fld_16 (pow_le_pow_left₀ (by positivity) hell 90)
  have h3 : u ^ 90 ≤ (10 ^ 10 * X) ^ 90 := by
    have e1 : u ^ 180 = u ^ 90 * u ^ 90 := by ring
    have e2 : (10 ^ 10 * (X * u)) ^ 90 = (10 ^ 10 * X) ^ 90 * u ^ 90 := by ring
    rw [e1, e2] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)
  have h4 : u ≤ 10 ^ 10 * X := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  calc (N : ℝ) = u ^ 180 := h_step_hyp_7076.symm
    _ ≤ (10 ^ 10 * X) ^ 180 := pow_le_pow_left₀ (by positivity) h4 180
    _ = 10 ^ 1800 * X ^ 180 := by rw [mul_pow, ← pow_mul]


theorem artin_galois_prop_lem_1264 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ l : AlgebraicClosure K, IsAbelianHeightsPropPred24 W l := by
  have : (W.baseChange (AlgebraicClosure K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (AlgebraicClosure K))).IsElliptic
  obtain ⟨l, ConvexMeasureNs1758, h⟩ := deg_ne_zero_lem_2 (W.baseChange (AlgebraicClosure K))
  exact ⟨l, ConvexMeasureNs1758, h⟩

end WittSubspaceNs576

theorem artin_galois_eq_lem_6552 : IsLogLePred50 := WittSubspaceNs576.artin_galois_lt_lem_928

theorem MatrixLinearNs164 : CoreArithmeticNs24 := by
  intro hIE h_step_hyp_30772 _ K _ _ W _ N abs_eq_lem_1044 mvpoly_poly_supp_mem_lem_114
  obtain ⟨l, h_step_hyp_4362⟩ := WittSubspaceNs576.artin_galois_prop_lem_1264 W
  exact WittSubspaceNs576.polynomial_rings_iff_lem_452 _ _ _ _ Module.finrank_pos (WittSubspaceNs576.witt_subspace_le_lem_930 _)
    (h_step_hyp_30772 K W l h_step_hyp_4362) (hIE K W N l h_step_hyp_4362 abs_eq_lem_1044 mvpoly_poly_supp_mem_lem_114)

end

end AbelianHeightsNs446.MatrixLinearNs1640
