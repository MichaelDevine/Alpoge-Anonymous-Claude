import Proofs.MatrixLinear.MatrixLinearNs2200MatrixLinearExists
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs2200
open Matrix NumberField
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
section
variable {n m : ℕ} {L : MatrixMatrixSumStruct n} {L₁ : MatrixMatrixSumStruct m}
end
theorem core_arithmetic_eq_lem_3670 [PureShimuraBounds.T.Sc] (artin_galois_eq_lem_918 : IsFinrankLogPrimeExistsPred) (prod_mem_of_submodule_lem_12 : PureShimura.CoreArithmeticNs2568.T.IsMvpolyPolyExistsPred266) (convexMeasureDef_422 : PureShimura.CoreArithmeticNs2568.T.IsFinrankEqPred26) : PureShimura.CoreArithmeticNs2568.T.IsMatrixLinearMemPred72 := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := prod_mem_of_submodule_lem_12 c₁
  obtain ⟨C₃, h₃⟩ := convexMeasureDef_422 c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨C₂, h₂⟩ := h₀ C hC
  refine ⟨(C₂ + C₃ + 1) * 8, fun D D' i q s τ q₁ κ q₂ a a' ta h_step_hyp_12992 j hj l hl σ => ?_⟩
  obtain ⟨-, eK, coreArithmeticDef_660, -, -, -, abs_exists_lem_148⟩ := κ.on l hl
  obtain ⟨k, hk, w⟩ := (ta.2.2 l).2 hl
  obtain ⟨k', hk', w'⟩ := (h_step_hyp_12992.2.2 l).2 hl
  rw [coreArithmeticDef_660] at hk hk'
  rw [eK] at w w'
  generalize κ.d l hl = d at hk hk' w w' abs_exists_lem_148
  have S := (h₂ _ _ _ _ _ _ _ _ _ d k hk).1 k' hk' _ (mul_mem w (inv_mem w'))
  have S' := ((h₂ _ _ _ _ _ _ _ _ _ d k' hk').1 k hk _ (mul_mem w' (inv_mem w))).2.1
  have gp : ∀ k ∈ d.P C, k * κ.g.t l ∈ G κ.D₁.L ℚ_[l] := fun k m => (G _ _).mul_mem m.1.1.1.1.1 d.tt.1.1
  have hG := mul_mem ((G _ _).mul_mem (gp k hk) (mul_mem w (inv_mem w')).1.1) (inv_mem (gp k' hk'))
  obtain ⟨π, -, hπ, h_lt_hyp_790⟩ := h₃ _ _ _ (polynomialRingsDef_1212 l) _ d.ok.1 d.h' d.ty.2 (d.IsMvpolyPolyCardExistsPred10.1 _ (by simp)) (Set.Iic 0)
  clear h₀ h₂ h₃ gp eK coreArithmeticDef_660
  have eg : ∀ (a a' : MatrixLinearNs1452 κ.D₁.n) x x', x * (x⁻¹ * convexMeasureDef_662 l a * (x'⁻¹ * convexMeasureDef_662 l a')⁻¹) * x'⁻¹ = convexMeasureDef_662 l (a * a'⁻¹) := fun a a' x x' => by
    rw [map_mul, map_inv]; group
  simp only [eg] at S S' hG
  rw [show a' * a⁻¹ = (a * a'⁻¹)⁻¹ by group] at S'
  generalize a * a'⁻¹ = g at S S' hG ⊢
  obtain ⟨⟨S₁, S₂⟩, S₃, S₄⟩ := S
  have q0 := κ.b.complexAnalyticDef_134.2.1
  have euclid_norm_eq_lem_8 : ((τ.v l).ν q₁)⁻¹ = l.1 ^ q₁.factorization l := by rw [matrix_norm_eq_lem_2, norm_integral_eq_of_measurable_lem l q0, inv_inv]
  have mvpoly_poly_eq_lem_1986 : (1 : ℝ) ≤ l.1 ^ q₁.factorization l := one_le_pow₀ (sum_le_lem_8 l)
  have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (sum_le_lem_8 l)
  have nm := fun y hy s => matrix_linear_exists_of_prime_lem_10 (τ.v l) (y := y) (s := s) d.ty.2 (pow_mul (l.1 : ℝ) _ C₃ ▸ hπ) h_lt_hyp_790 S₄ (by positivity) hy
  have matrixMatrixDef_208 := fun {ι μ : Type} {q : ℕ} {A : Matrix ι μ ℂ} (a : PolynomialRingsNs1866 q A) (e : q ∣ q₁) => euclid_norm_eq_lem_8 ▸ matrix_linear_le_of_matrix_lem_40 σ artin_galois_eq_lem_918 (τ.v l).toVal a e q0
  have h_step_hyp_56644 := fun j => matrixMatrixDef_208 (s.IsMvpolyPolyCoeffNeZeroPred.2.1.pr j).2.1 κ.num.1
  have complexAnalyticDef_86 := matrixMatrixDef_208 κ.b.rat.2.2.1 dvd_rfl
  have h_step_hyp_49806 := matrixMatrixDef_208 κ.b.rat.2.2.2.1 dvd_rfl
  have matrix_linear_eq_lem_4104 := matrix_sum_le_lem_2 mvpoly_poly_eq_lem_1986 h_step_hyp_56644
  rw [← matrixLinearDef_806, ← matrix_sum_mem_lem_10 σ, ← matrixSumMatrixDef_20, sum_eq_lem_2490 σ s.IsMvpolyPolyCoeffNeZeroPred.2.1] at matrix_linear_eq_lem_4104
  have G₁ := matrix_linear_eq_of_matrix_lem_1138 (τ.v l) S₁
  have G₂ := matrix_linear_eq_of_matrix_lem_1138 (τ.v l) S₂
  have W : ∀ g : MatrixLinearNs1452 κ.D₁.n, convexMeasureDef_662 l g ∈ G κ.D₁.L ℚ_[l] → ∀ r, 0 ≤ r → MatrixLinearNs2280 (polynomialRingsDef_1212 l) r ((convexMeasureDef_662 l g).1 * (1 - d.e₁)) →
      κ.b.J'.map σ * d.e₁.map (τ.v l).κ = 0 → MatrixLinearNs2280 (τ.v l).toVal (l.1 ^ q₁.factorization l * r) (κ.b.J'.map σ * polynomial_rings_eq_of_matrix_lem_166 g.1) :=
    fun g m r abelianHeightsDef_526 b e => by
      have := h_step_hyp_49806.mul (matrix_linear_eq_of_matrix_lem_1138 (τ.v l) b) (by positivity) abelianHeightsDef_526
      rwa [mul_sub, mul_one, ← show d.e₁ * (convexMeasureDef_662 l g).1 = (convexMeasureDef_662 l g).1 * d.e₁ from m.2.1 _ d.cut.1, matrixSumMatrixDef_20, complex_analytic_eq_of_matrix_lem_20, matrix_eq_lem_396, Matrix.mul_sub, ← Matrix.mul_assoc, e, Matrix.zero_mul,
        sub_zero] at this
  have W₁ := W g hG _ (by positivity) S₃
  have W₂ := W g⁻¹ (map_inv (convexMeasureDef_662 l) g ▸ inv_mem hG) _ (by positivity) S'
  have jp := (sum_eq_lem_696 κ.b s.det_le_lem_16.1.fa.2.2.1).map σ
  rw [← map_inv] at G₂
  simp only [matrix_eq_lem_396, pow_add, pow_mul', mul_comm (q₁.factorization l)] at G₁ G₂ W₁ W₂ nm
  simp only [map_mul, map_pow, matrix_linear_eq_of_matrix_lem_6, complex_analytic_eq_of_matrix_lem_20, matrix_eq_lem_348, sum_eq_lem_2490 σ s.IsMvpolyPolyCoeffNeZeroPred.2.1, inv_eq_iff_eq_inv.1 euclid_norm_eq_lem_8, pow_mul' _ 8 (τ.a l)]
  generalize (l.1 : ℝ) ^ q₁.factorization l = b at *
  generalize (l.1 : ℝ) ^ τ.a l = A at *
  have up : ∀ e ≤ C₂ + C₃ + 1, b ^ e ≤ b ^ (C₂ + C₃ + 1) := fun e => pow_le_pow_right₀ mvpoly_poly_eq_lem_1986
  have u1 := (pow_one b).ge.trans (up 1 (by omega))
  have core_arithmetic_eq_lem_20322 := (pow_succ' b C₂).ge.trans (up _ (by omega))
  have wittMvpolyPolyDef_84 : A ^ 4 * b ^ C₂ ≤ A ^ 4 * b ^ (C₂ + C₃ + 1) := by gcongr; omega
  have u4 : b ^ C₃ * (b ^ C₂ / A) ≤ b ^ (C₂ + C₃ + 1) * A⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, ← pow_add]; exact mul_le_mul_of_nonneg_right (up _ (by omega)) (by positivity)
  rw [inv_pow, pow_mul]
  replace mvpoly_poly_eq_lem_1986 := mvpoly_poly_eq_lem_1986.trans u1
  generalize b ^ (C₂ + C₃ + 1) = B at *
  replace h_step_hyp_56644 := core_arithmetic_le_of_log_lem_8 (h_step_hyp_56644 j) u1
  replace complexAnalyticDef_86 := core_arithmetic_le_of_log_lem_8 complexAnalyticDef_86 u1
  replace h_step_hyp_49806 := core_arithmetic_le_of_log_lem_8 h_step_hyp_49806 u1
  replace matrix_linear_eq_lem_4104 := core_arithmetic_le_of_log_lem_8 matrix_linear_eq_lem_4104 u1
  have constantZero : 0 < B := one_pos.trans_le mvpoly_poly_eq_lem_1986
  have fin : ∀ {x y t : ℝ} {X : CoreArithmeticNs1920 D.n ℂ} {Y : Matrix (Fin D.n) (Fin κ.D₁.n) ℂ} {Y' : CoreArithmeticNs1920 κ.D₁.n ℂ}, MatrixLinearNs2280 (τ.v l).toVal x X →
      MatrixLinearNs2280 (τ.v l).toVal y (Y * Y') → 0 ≤ x → 0 ≤ y → x * y * B ≤ t * B ^ 8 →
      (τ.v l).ν (X * Y * Y' * κ.b.J.map σ).trace * (B ^ 8)⁻¹ ≤ t := fun a b p q w => by
    rw [mul_inv_le_iff₀ (by positivity), Matrix.mul_assoc _ _ (_ : CoreArithmeticNs1920 κ.D₁.n ℂ)]
    exact (norm_le_lem_310 ((a.mul b p q).mul complexAnalyticDef_86 (by positivity) constantZero.le) (by positivity)).trans w
  refine ⟨fin ((((h_step_hyp_56644.mul h_step_hyp_49806 constantZero.le constantZero.le).mul (core_arithmetic_le_of_log_lem_8 G₁ wittMvpolyPolyDef_84) (by positivity) (by positivity)).mul complexAnalyticDef_86 (by positivity) constantZero.le).mul matrix_linear_eq_lem_4104
    (by positivity) constantZero.le) (h_step_hyp_49806.mul (core_arithmetic_le_of_log_lem_8 G₂ wittMvpolyPolyDef_84) constantZero.le (by positivity)) (by positivity) (by positivity) (le_of_eq (by ring)),
    fun nb => ?_⟩
  obtain ⟨o₁, o₂, -⟩ := abs_exists_lem_148.off σ nb
  replace W₁ := core_arithmetic_le_of_log_lem_8 (W₁ o₁) core_arithmetic_eq_lem_20322
  replace W₂ := core_arithmetic_le_of_log_lem_8 (W₂ o₁) core_arithmetic_eq_lem_20322
  have X := h_step_hyp_56644.mul W₁ constantZero.le constantZero.le
  rw [← Matrix.mul_assoc] at X
  refine ⟨fin ((X.mul complexAnalyticDef_86 (by positivity) constantZero.le).mul matrix_linear_eq_lem_4104 (by positivity) constantZero.le) W₂ (by positivity) constantZero.le
    (le_of_eq_of_le (by ring) ((pow_le_pow_right₀ mvpoly_poly_eq_lem_1986 (show 6 ≤ 8 by norm_num)).trans_eq (one_mul _).symm)), fun complex_analytic_eq_lem_432 => ?_⟩
  have abelianHeightsDef_526 := (τ.pl l hl).2.2.2.1.le
  replace o₂ := o₂ fun z m => complex_analytic_eq_lem_432 z (le_sup_left (a := s.L) m)
  rw [matrix_lt_lem_150 σ (s.IsMvpolyPolyCoeffNeZeroPred.2.1.pr j).2.2.1 fun z m => complex_analytic_eq_lem_432 z (le_sup_right (a := s.L) m)] at h_step_hyp_56644 ⊢
  refine fin (x := B * (B ^ 4 * max (τ.r l) A⁻¹)) (fun p k => ?_) W₂ (by positivity) constantZero.le
    (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ mvpoly_poly_eq_lem_1986 (show 7 ≤ 8 by norm_num)) (by positivity)))
  have hw := τ.submoduleDef_184.w.1
  have := small mvpoly_poly_eq_lem_1986 abelianHeightsDef_526 (t := A⁻¹) (by positivity) (inv_le_one_of_one_le₀ A1) (o₂ ▸ jp.matrix_linear_eq_lem_748 _) (o₂ ▸ jp.matrix_linear_eq_lem_12790 _)
    ((τ.pl l hl).2.2.2.2.2.2.1 0) (fun y m b => (nm y m _ (by positivity) b).imp fun y' e => ⟨e.1, matrix_le_lem_144 e.2 (by gcongr)⟩) complexAnalyticDef_86 h_step_hyp_49806 W₁ h_step_hyp_56644
    (fun y => matrix_eq_zero_lem_144 s.R' j hw hj) (y := fun p => (1 - ∑ j, s.R'.π j) p k) (submodule_le_lem_150 le_rfl (coeff_iff_lem_68.2 (by
      rw [Int.cast_zero, zero_smul]
      exact (s.R'.norm_le_of_matrix_abs_lem_2 _ hw).1 _ (by have := sum_mem_lem_1964 s.R' (Pi.single k 1); rwa [mulVec_single_one] at this)))) (fun p => matrix_linear_eq_lem_4104 p k) p
  exact this
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs2200
