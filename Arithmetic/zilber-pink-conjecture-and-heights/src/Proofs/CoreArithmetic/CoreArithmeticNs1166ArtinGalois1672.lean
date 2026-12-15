import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.ConvexMeasure.CoreArithmeticNs1166ProdEqMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.CoreArithmeticNs1166
open PureShimura PureShimura.PolynomialRingsNs280 Matrix Metric
open ComplexAnalyticNs6 (ComplexAnalyticNs30)
variable {D : PolynomialRingsNs280} {c : ComplexAnalyticNs30 D} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
theorem artin_galois_prop_lem_1672 (h : D.ComplexAnalyticNs154 f) : DifferentiableOn ℂ (fun v => f (c.pt v)) c.Ω := by
  obtain ⟨φ, p, q⟩ := h
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v m => by rw [← (c.bij.2 _ (c.bij.1 v m).1).2.2, (c.bij.1 v m).2]
  exact (p.comp c.B.mulVecLin.toContinuousLinearMap.differentiableOn fun v m => ⟨_, (c.bij.1 v m).1, e v m⟩).congr
    fun v m => (q _ (c.bij.1 v m).1).trans (congrArg φ (e v m))
theorem core_arithmetic_prop_lem_3530 {R b₁ b₂ b₃ b₄ T b : ℕ} (MatrixLinearNs1918 : 0 < R) (l₁ : 2 * R ≤ b₁) (l₂ : (b₁ * (1 + b₁)) ^ b₁ ≤ b₂) (l₂' : 8 * b₁ ≤ b₂)
    (l₃ : (b₁ * (2 * b₂)) ^ b₁ ≤ b₃) (l₄ : ((b₁ * (1 + b₃)) ^ b₁) ^ (R + 1) ≤ b₄) (p₄ : 0 < b₄) (e : T = (2 * b₄) ^ 2 ^ b₂ ^ 3)
    (l₅ : (b₁ * (4 * b₂ ^ 3 * T)) ^ b₁ ≤ b) (l₆ : 2 * T + b₁ * (R + 2) ≤ b) (matrixLinearDef_1292 : IsNormLePred20 D b₁) (ch : CoreArithmeticNs812 D b₁ c) (hn : IsNormExistsPred44 D R b₁) :
    IsNormLePred26 D R b := fun k hk f s hf x hx h => by
  obtain ⟨C, m, hC⟩ := hf.1.2
  have x1 := artin_galois_prop_lem_1860 (by omega : R ≤ b₁) hx
  obtain ⟨σ, hσ⟩ := Real.exists_isLUB (s := (fun y => ‖f y‖) '' IsCoreArithmeticEqPred2670 D b₁) ⟨_, x, x1, rfl⟩ ⟨|C| * (1 + b₁) ^ m, by
    rintro _ ⟨y, a, rfl⟩
    exact (hC y a.1).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by linarith [a.2]) m) (by positivity) (abs_nonneg C))⟩
  have g := matrixLinearDef_1292 k f σ hf fun y m => hσ.1 ⟨y, m, rfl⟩
  have h_step_hyp_7516 := (norm_nonneg _).trans (hσ.1 ⟨x, x1, rfl⟩)
  obtain ⟨a, a1, a0, hn⟩ := hn
  have MatrixLinearNs2180 : 0 < T := by rw [e]; positivity
  have p₂ : 0 < b₂ := by omega
  have abelianHeightsDef_526 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 MatrixLinearNs1918
  have r1 : (2 * R : ℝ) ≤ b₁ := by exact_mod_cast l₁
  have r2 : (8 * b₁ : ℝ) ≤ b₂ := by exact_mod_cast l₂'
  have matrix_linear_le_lem_1950 : (1 : ℝ) ≤ b₄ := Nat.one_le_cast.2 p₄
  have h_le_hyp_4554 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 MatrixLinearNs2180
  have h_le_hyp_11092 : (16 : ℝ) ≤ b₂ := by linarith
  have h_ne_zero_hyp_1158 : (0 : ℝ) < b₂ := by linarith
  have pb : ∀ y ∈ IsCoreArithmeticEqPred2670 D b₁, mvpoly_poly_coeff_ne_zero_lem b₁ y ≤ b₂ := fun y m => artin_galois_le_lem_3524 m.2 l₂
  have IsCoreArithmeticLtPred24 : ∀ y ∈ IsCoreArithmeticEqPred2670 D b₁, ∀ v ∈ closedBall (c.cd y) (b₂ : ℝ)⁻¹, v ∈ c.Ω ∧ ‖c.pt v - y‖ ≤ b₂ * ‖v - c.cd y‖ := fun y m v n =>
    ((ch.2.2 y m.1).2.1 v (closedBall_subset_closedBall (inv_anti₀ norm_le_lem_444 (pb y m)) n)).imp_right
      (·.trans (mul_le_mul_of_nonneg_right (pb y m) (norm_nonneg _)))
  have norm_sum_eq_lem_28 : ∀ v ∈ closedBall (c.cd x) (b₂ ^ 2 : ℝ)⁻¹, ∃ v' ∈ closedBall v ((b₂ ^ 2 : ℝ)⁻¹ * (T : ℝ)⁻¹ / 4), ‖f (c.pt v')‖ ≤ s := fun v n => by
    obtain ⟨o, u⟩ := IsCoreArithmeticLtPred24 x x1 v (closedBall_subset_closedBall (inv_anti₀ h_ne_zero_hyp_1158 (by nlinarith)) n)
    have u' : ‖c.pt v - x‖ ≤ 1 / b₂ := u.trans ((mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 n) h_ne_zero_hyp_1158.le).trans_eq (by field_simp))
    obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := c.bij.1 v o
    obtain ⟨α, q, w⟩ := hn x hx (4 * b₂ ^ 3 * T) (by positivity) _ matrix_linear_le_lem_2040
      (u'.trans (one_div_le_one_div_of_le (Nat.cast_pos.2 a0) (Nat.cast_le.2 (by omega))))
    have z : H.matrix_linear_eq_lem_120 D α x ∈ D.X := q.1.2.2.2 x hx.1
    rw [norm_sub_rev] at w
    push_cast at w
    have i : 1 / (b₂ : ℝ) ≤ 1 / (2 * R) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have i' : 1 / (2 * R : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    refine ⟨c.cd (H.matrix_linear_eq_lem_120 D α x), mem_closedBall_iff_norm.2 ?_, ?_⟩
    · have := (ch.2.2 _ matrix_linear_le_lem_2040).2.2 _ z
      rw [polynomial_rings_le_lem_1078] at this
      exact this.trans ((mul_le_mul (pb _ ⟨matrix_linear_le_lem_2040, by linarith [norm_sub_norm_le (c.pt v) x, hx.2]⟩) w (norm_nonneg _) h_ne_zero_hyp_1158.le).trans_eq (by field_simp))
    rw [(c.bij.2 _ z).2.1]
    refine h α (core_arithmetic_le_lem_2576 q l₅) ((norm_sub_le_norm_sub_add_norm_sub _ (c.pt v) _).trans ((add_le_add ((w.trans
      (one_div_le_one_div_of_le h_ne_zero_hyp_1158 ?_)).trans i) (u'.trans i)).trans_eq (by field_simp; ring)))
    have : (b₂ : ℝ) ≤ b₂ ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
    nlinarith
  have s0 : 0 ≤ s := (norm_sum_eq_lem_28 _ (mem_closedBall_self (by positivity))).elim fun _ h => (norm_nonneg _).trans h.2
  have key : σ ≤ 2 * T * s := not_lt.1 fun n => by
    have matrixLinearDef_486 : ∀ y ∈ IsCoreArithmeticEqPred2670 D b₁, ball (c.cd y) (2 * (2 * b₂ : ℝ)⁻¹) ⊆ c.Ω := fun y m v n =>
      (IsCoreArithmeticLtPred24 y m v (closedBall_subset_closedBall (le_of_eq (by field_simp)) (ball_subset_closedBall n))).1
    have eT : (2 * b₄ : ℝ)⁻¹ ^ 2 ^ b₂ ^ 3 = (T : ℝ)⁻¹ := by rw [inv_pow, e]; push_cast; rfl
    have : σ ≤ σ * b₄ * (2 * b₄ : ℝ)⁻¹ := hσ.2 (by
      rintro _ ⟨y, m, rfl⟩
      rw [← (c.bij.2 y m.1).2.1]
      refine matrix_linear_prop_of_matrix_lem (G := fun v => f (c.pt v)) (w := c.cd y) (n := b₂ ^ 3) (r := (b₂ ^ 2 : ℝ)⁻¹) c.op.2.1 (artin_galois_prop_lem_1672 hf.1.1) (fun v o => (g _ (c.bij.1 v (o (mem_ball_self (by positivity)))).1).trans
        (mul_le_mul_of_nonneg_left ?_ h_step_hyp_7516)) (matrixLinearDef_486 x x1) (matrixLinearDef_486 y m) (by positivity) ((norm_sub_le_of_le (ch.2.2 y m.1).1 (ch.2.2 x hx.1).1).trans ?_)
        (by positivity) ?_ (by positivity) (inv_le_one_of_one_le₀ (by linarith)) fun v o => ?_
      · refine (pow_le_pow_right₀ core_arithmetic_le_lem_1252 (Nat.succ_le_succ hk)).trans ((pow_le_pow_left₀ norm_le_lem_444.le (artin_galois_le_lem_3524 (a := b₃)
          ((ch.2.1 v _ (by linarith) o).trans ?_) le_rfl) _).trans ?_)
        exacts [by exact_mod_cast l₃, by exact_mod_cast l₄]
      · rw [show ((b₂ ^ 3 : ℕ) : ℝ) * (b₂ ^ 2 : ℝ)⁻¹ = b₂ by push_cast; field_simp]
        linarith
      · rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [eT]
      refine (norm_sum_eq_lem_28 v o).imp fun v' w => ⟨w.1, w.2.trans ?_⟩
      rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
      nlinarith)
    rw [show σ * b₄ * (2 * b₄ : ℝ)⁻¹ = σ / 2 by field_simp] at this
    nlinarith
  intro y m
  refine (g y m).trans ((mul_le_mul_of_nonneg_right key (pow_pos norm_le_lem_444 _).le).trans ?_)
  rw [mul_comm _ s, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul ?_ (norm_le_lem_62 (Nat.mul_le_mul_left _ (by omega))) (pow_pos norm_le_lem_444 _).le norm_le_lem_444.le) (artin_galois_eq_lem_318 l₆)) s0
  exact_mod_cast core_arithmetic_le_lem_3840 (y := y) (b := 2 * T) (by omega)
open ArtinGaloisNs2270 in
theorem core_arithmetic_eq_lem_9302 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (matrixLinearDef_1292 : IsMatrixExistsPred44 F) (ch : IsDiffExistsPred10 F) (hn : ConvexMeasureNs2026 F) : IsExpNormExistsPred6 (IsCombinatoricsGraphLePred60 F) := fun D R b s l => by
  obtain ⟨c, hc⟩ := (ch D R _ s le_rfl).1
  have MatrixLinearNs1918 : 65536 ≤ R := s.1
  have l₁ : 2 * R ≤ F R := (up (core_arithmetic_le_lem_90 s.1 (j := 0) (IsAbelianHeightsLePred24 s.1 (by omega)) le_rfl)).trans (g.le R)
  have B : ContainsSpecialLinear (F R) := MatrixLinearNs1918.trans (by omega)
  have n : ∀ {j}, F R ≤ A j (F R) := IsIdealAbsExistsPred le_rfl
  have k : ∀ {j a}, a ≤ 8 → a ≤ A j (F R) := fun h => IsAbelianHeightsLePred24 B (by omega)
  have u : A 3 (F R) ^ 3 ≤ A 4 (F R) := tensorPower B le_rfl (k (by omega))
  have t : (2 * A 10 (F R)) ^ 2 ^ A 3 (F R) ^ 3 ≤ A 12 (F R) := tensorPower B (core_arithmetic_le_lem_90 B (k (by omega)) le_rfl) (up (tensorPower B (k (by omega)) u))
  exact core_arithmetic_prop_lem_3530 (b₃ := A 6 (F R)) (by omega) l₁ (tensorPower B (core_arithmetic_le_lem_90 B n (ad B (k (by omega)) n)) n) (core_arithmetic_le_lem_90 B (k le_rfl) n) (tensorPower B (core_arithmetic_le_lem_90 B n (core_arithmetic_le_lem_90 B (k (by omega)) le_rfl)) n)
    (tensorPower B (tensorPower B (core_arithmetic_le_lem_90 B n (ad B (k (by omega)) le_rfl)) n) (IsIdealAbsExistsPred (by omega))) (k (a := 1) (by omega)) rfl
    ((tensorPower B (core_arithmetic_le_lem_90 B n (core_arithmetic_le_lem_90 B (core_arithmetic_le_lem_90 B (k (by omega)) (up u)) t)) n).trans ((core_arithmetic_le_lem_4370 g (by omega)).trans l))
    ((ad B (core_arithmetic_le_lem_90 B (k (by omega)) t) (core_arithmetic_le_lem_90 B n (IsIdealAbsExistsPred (by omega)))).trans ((core_arithmetic_le_lem_4370 g (by omega)).trans l)) (matrixLinearDef_1292 D R _ s le_rfl) hc (hn D R _ s le_rfl)
end PureShimuraBounds.PolynomialRingsNs736.CoreArithmeticNs1166
