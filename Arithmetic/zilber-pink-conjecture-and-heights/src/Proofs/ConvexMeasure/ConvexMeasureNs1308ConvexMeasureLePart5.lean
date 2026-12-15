module
public import Proofs.ConvexMeasure.MatrixLinearNs370MatrixLinearLePart2
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart18
public import Proofs.ConvexMeasure.ConvexMeasureNs1308CoreArithmeticLePart2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_580 : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ≤ 1 / 100 ∧ (convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 10 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 0 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s ht hl
  have h₀ : 0 ≤ (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) := sq_nonneg _
  have h₁ : (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ≤ 1 / 100 :=
    calc (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ≤ (10 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (le_trans (by norm_num) ht))
          (inv_anti₀ (by norm_num) ht) 2
      _ = 1 / 100 := by norm_num
  refine ⟨(core_arithmetic_le_lem_3084 h₀ (by linarith)).trans h₁, ?_⟩
  rw [convexMeasureDef_912, Real.coe_toNNReal _ (by unfold polynomial_rings_prop_lem_12; positivity), polynomial_rings_prop_lem_12]
  nlinarith
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.zmod_prop_lem_64 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ p : PolynomialRingsNs922 C₀ s.J,
    CoreArithmeticNs48 (zmodDef_310 (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.convexMeasureDef_254 C₀)) s.J⁻¹ := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s matrix_eq_zero_lem_168 p c
  have pos : 0 < s.J := by linarith
  have hp : 2 * s.J ≤ (p.1 : ℕ) := le_trans (by nlinarith) (prime_card_le_lem_16 h₀ (by linarith) p)
  have hm : 2 * s.J ≤ (s.convexMeasureDef_254 C₀ + 1 : ℕ) :=
    calc 2 * s.J ≤ s.J ^ 2 := by nlinarith
      _ ≤ s.J ^ (3 * C₀) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := by exact_mod_cast (Nat.lt_floor_add_one _).le
  have card : ((((s.convexMeasureDef_254 C₀ + 1) / (p.1 : ℕ) + 1 : ℕ)) : ℝ) ≤ s.J⁻¹ * (s.convexMeasureDef_254 C₀ + 1 : ℕ) :=
    calc _ ≤ ((s.convexMeasureDef_254 C₀ + 1 : ℕ) : ℝ) / (p.1 : ℕ) + 1 := by rw [Nat.cast_succ]; gcongr; exact Nat.cast_div_le
      _ ≤ (s.convexMeasureDef_254 C₀ + 1 : ℕ) / (2 * s.J) + (s.convexMeasureDef_254 C₀ + 1 : ℕ) / (2 * s.J) := by
          gcongr
          exact (one_le_div (by positivity)).2 hm
      _ = _ := by field_simp; ring
  rw [Fintype.card_fin]
  exact le_trans (by exact_mod_cast card_le_of_prime_lem_12 _ _ _ c) card
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.log_le_lem_962 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] (hm : k ≤ 2 * n + 51) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ k' ≤ k,
    100 * Real.log (s.matrix_linear_le_lem_4 n C₀ k') ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 3 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2348 n (C₀ := C₀) (by omega),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 (100 * (k * ((n + 4) * C₀ + 21) + 2)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2918 n C₀ hm),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))]
    with s ⟨_, hD, _⟩ ht h1 matrix_eq_zero_lem_168 k' hk
  have base : (1 : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ := (one_le_pow₀ matrix_eq_zero_lem_168).trans (Nat.le_ceil _)
  have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ k := one_le_pow₀ base
  have log_le_lem_474 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have : Real.log (s.matrix_linear_le_lem_4 n C₀ k') ≤ (k * ((n + 4) * C₀ + 21) + 2) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) :=
    calc Real.log (s.matrix_linear_le_lem_4 n C₀ k') ≤ Real.log (3 * (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ k) := by
          refine Real.log_le_log (by exact_mod_cast Nat.succ_pos _) ?_
          rw [Sc.matrix_linear_le_lem_4]
          push_cast
          linarith [pow_le_pow_right₀ base hk]
      _ = Real.log 3 + k * s.CoreArithmeticNs2686 n C₀ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.CoreArithmeticNs2686]
      _ ≤ 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + k * (((n + 4) * C₀ + 21) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ 100 * (k * ((n + 4) * C₀ + 21) + 2) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by linarith
    _ ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by gcongr
    _ ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num)
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.log_le_lem_566 (n C₀ : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ p : PolynomialRingsNs922 C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.log_eventually_lem_28,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 (n * (C₀ + 1)) 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2984 n C₀) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518] with s h_log_le_hyp_1168 hl ⟨ht, _, matrix_eq_zero_lem_168⟩ p
  have h_le_hyp_5118 : 2 ≤ s.J := by linarith
  have : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) := by
          refine Real.log_le_log (by exact_mod_cast p.1.2.pos) (p.2.2.trans ?_)
          rw [pow_succ']
          gcongr
      _ ≤ (C₀ + 1) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by rw [Real.log_pow]; push_cast; exact mul_le_mul_of_nonneg_left h_log_le_hyp_1168 (by positivity)
  rw [Nat.cast_pow, Real.log_pow]
  calc _ ≤ n * ((C₀ + 1) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) := by gcongr
    _ ≤ s.J := by linarith
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2012 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ k,
    ((s.convexMeasureDef_254 C₀ + 1 : ℕ) * (s.matrix_linear_le_lem_4 n C₀ k : ℝ)) / s.matrix_linear_le_lem_4 n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2348 n (C₀ := C₀) (by omega),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s ⟨_, _, hb⟩ matrix_eq_zero_lem_168 k
  have one : 1 ≤ s.J ^ C₀ := one_le_pow₀ matrix_eq_zero_lem_168
  have base : (1 : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ := (one_le_pow₀ matrix_eq_zero_lem_168).trans (Nat.le_ceil _)
  have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ k := one_le_pow₀ base
  have nodes : ((s.convexMeasureDef_254 C₀ + 1 : ℕ) : ℝ) ≤ 2 * (s.J ^ C₀) ^ 3 := by
    have : (s.convexMeasureDef_254 C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
    rw [pow_mul'] at this
    push_cast
    linarith [one_le_pow₀ (n := 3) one]
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 6 * (s.J ^ C₀) ^ 3 * s.J ^ 4 ≤ s.ArtinGaloisStruct12 n C₀ :=
    calc _ ≤ (2 * s.J ^ C₀) ^ 3 * s.J ^ 4 := by gcongr; nlinarith [one_le_pow₀ (n := 3) one]
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by gcongr <;> linarith
      _ ≤ _ := hb
  rw [inv_pow, ← one_div, div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos _) (by positivity), one_mul]
  simp only [Sc.matrix_linear_le_lem_4, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at nodes ⊢
  calc _ ≤ 2 * (s.J ^ C₀) ^ 3 * (3 * (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ k) * s.J ^ 4 := by gcongr; linarith
    _ = (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ k * (6 * (s.J ^ C₀) ^ 3 * s.J ^ 4) := by ring
    _ ≤ (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ k * s.ArtinGaloisStruct12 n C₀ := by gcongr
    _ ≤ _ := by rw [pow_succ]; linarith
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_386 : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, (s.mvpolyPolyDef_720 16 : ℝ) = s.convexMeasureDef_126 16 ∧ s.convexMeasureDef_126 16 * s.lam ^ 4 ≤ 1 ∧ s.convexMeasureDef_126 16 ≤ 1 ∧ s.convexMeasureDef_126 17 ≤ 1 / 2 ∧
    ∀ r : ℕ, r * s.convexMeasureDef_126 16 ≤ s.lam ^ 4 → 80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.convexMeasureDef_126 16 ≤ 1 / 2 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 80 60 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_106 324 4 11 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_106 2 0 16 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s hl matrix_eq_zero_lem_168 h₁ h₂
  have pos : 0 < s.lam := by linarith
  have h_lt_hyp_42 : 0 < s.J := lt_of_lt_of_le (by positivity) matrix_eq_zero_lem_168
  have h_lt_hyp_1476 : ∀ c, 0 < s.convexMeasureDef_126 c := fun c => by unfold Sc.convexMeasureDef_126; positivity
  have ti₁ : ∀ c, s.convexMeasureDef_126 c ≤ 1 := fun c => pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)
  have small : s.convexMeasureDef_126 16 * s.lam ^ 4 ≤ 1 / 324 := by linarith [ti₁ 11]
  refine ⟨Real.coe_toNNReal _ (h_lt_hyp_1476 16).le, by linarith, ti₁ 16, by linarith [ti₁ 16], fun r hr => ⟨?_, ?_⟩⟩
  · have steps : (r : ℝ) ≤ s.lam ^ 20 := by
      rw [Sc.convexMeasureDef_126, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hr
      exact hr.trans_eq (by ring)
    calc _ ≤ 80 * (s.lam ^ 20) ^ 3 * (80 * s.lam ^ 60)⁻¹ := by gcongr
      _ = 1 := by field_simp
  · refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
    nlinarith [mul_le_mul_of_nonneg_right hr (h_lt_hyp_1476 16).le]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3206 (a : ℕ)
    (h_le_hyp_2918 : 2 * a + 3 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, 3 + 20 * √(2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 * s.lam + 1) ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a * s.lam := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 (43 ^ 2) (2 * (a + 1)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518] with s h ⟨ht, hl, _⟩
  clear h_le_hyp_2918
  have root : 43 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le (by rw [mul_pow, ← pow_mul']; exact h)
  have one : 1 ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * √s.lam := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (by linarith))
  have sq : ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * √s.lam) ^ 2 = (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 * s.lam := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  have main : √(2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 * s.lam + 1) ≤ 2 * ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * √s.lam) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504, inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ a * (43 * ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * √s.lam)) := by gcongr; linarith
    _ = 43 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ (a + 1) * √s.lam := by ring
    _ ≤ √s.lam * √s.lam := by gcongr
    _ = s.lam := Real.mul_self_sqrt (by linarith)
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
