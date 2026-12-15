import Proofs.CoreArithmetic.MatrixLinearNs1368MvpolyPolyLe
import Proofs.ArtinGalois.XAbelianHeightsNs490

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.H.X
open MvPolynomial W V K
open LinearRecurrenceNs124 (MvpolyPolyStruct30)
open MatrixLinearNs2372.F (AlgebraicNumbers)
theorem abs_eq_lem_1518 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {e c₁ c₂ c₃ h_step_hyp_20200 : ℕ} {c₄ : ℝ} (_ : e ≤ submoduleAbsDef_18) (_ : c₁ ≤ submoduleAbsDef_18) (_ : c₂ ≤ submoduleAbsDef_18) (_ : c₃ ≤ submoduleAbsDef_18) (s : |c₄| ≤ submoduleAbsDef_18) (_ : h_step_hyp_20200 ≤ submoduleAbsDef_18) :
    PureShimuraBounds.MatrixLinearNs1368.PolynomialRingsNs1260 (PureShimuraBounds.A 30 submoduleAbsDef_18) fun x => polynomial_rings_eq_lem_3516 (mvpoly_poly_eq_lem_1986 e ((x + 2) ^ c₁ + x)) (polynomial_rings_eq_lem_4406 c₂ c₃ h_step_hyp_20200 ((x + 2) ^ c₁ + x)) |c₄| ((x + 2) ^ c₁ + x) := by
  obtain ⟨Y, hy, e⟩ : ∃ Y, PureShimuraBounds.MatrixLinearNs1368.PolynomialRingsNs1260 (PureShimuraBounds.A 3 submoduleAbsDef_18) Y ∧ ∀ x, (x + 2) ^ c₁ + x = Y x := ⟨_, by
    show PureShimuraBounds.MatrixLinearNs1368.PolynomialRingsNs1260 _ fun x => (x + 2) ^ c₁ + x
    repeat' first | (with_reducible first | apply PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_60 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.pm abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.tensorPower abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.matrixLinearDef_1376 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.submoduleAbsDef_2 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_192 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_ne_zero_lem_70 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.suppCoeffSumDef_2 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | (apply PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred; assumption) | assumption) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide), fun _ => rfl⟩
  simp only [e, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516]
  repeat' first | (with_reducible first | apply PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_60 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.pm abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.tensorPower abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.matrixLinearDef_1376 abs_lt_lem_418 | exact hy.mono (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)) | exact PureShimuraBounds.MatrixLinearNs1368.card_abs_prod_le_lem abs_lt_lem_418 s | exact PureShimuraBounds.MatrixLinearNs1368.submoduleAbsDef_2 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_192 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_ne_zero_lem_70 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.suppCoeffSumDef_2 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | (apply PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred; assumption) | assumption) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)
end PureShimura.PolynomialRingsNs1568.H.X
namespace PureShimura.PolynomialRingsNs1568.H.X
open MvPolynomial W V K
open LinearRecurrenceNs124 (MvpolyPolyStruct30)
open MatrixLinearNs2372.F (AlgebraicNumbers)
theorem matrix_linear_exists_of_abs_lem_12 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (polynomial_rings_prop_lem_342 : IsMvpolyPolyValIffPred2) (derivDef_58 : PolynomialRingsStruct108) {n : ℕ} (h0 : n ≤ submoduleAbsDef_18) (cl : ∀ e ≤ n, ∃ c : ℝ, |c| ≤ submoduleAbsDef_18 ∧ ArtinGaloisNs950 e c) (rk : ∃ c ≤ submoduleAbsDef_18, PolynomialRingsNs2058 c)
    (IsMvpolyPolyCoeffNeZeroPred : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : IsPolynomialRingsNeZeroPred46 => h n) c) (pt : ∀ e ≤ n, ∃ c ≤ submoduleAbsDef_18, MatrixLinearNs2362 e c) (mvpoly_poly_le_of_submodule_lem : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : H.IsCardTotDegValExistsPred => h n) c) :
    ∃ c ≤ PureShimuraBounds.A 30 submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : IsDetExistsPred32 => h n) c := by
  choose! c₃ s₃ pt using pt
  choose! c₄ s₄ cl using cl
  obtain ⟨h_step_hyp_20200, s₅, rk⟩ := rk
  obtain ⟨c₁, s₁, mvpoly_poly_le_of_submodule_lem⟩ := mvpoly_poly_le_of_submodule_lem
  obtain ⟨c₂, s₂, IsMvpolyPolyCoeffNeZeroPred⟩ := IsMvpolyPolyCoeffNeZeroPred
  replace rk := fun D => rk D
  replace mvpoly_poly_le_of_submodule_lem := fun D => mvpoly_poly_le_of_submodule_lem D
  replace IsMvpolyPolyCoeffNeZeroPred := fun D => IsMvpolyPolyCoeffNeZeroPred D
  obtain ⟨c, s₀, hc⟩ : ∃ c ≤ PureShimuraBounds.A 30 submoduleAbsDef_18, ∀ e ≤ n, c₁ ≤ c ∧ ∀ x : ℝ, x ≥ 0 → |polynomial_rings_eq_lem_3516 (mvpoly_poly_eq_lem_1986 e ((x + 2) ^ c₁ + x)) (polynomial_rings_eq_lem_4406 c₂ (c₃ e) h_step_hyp_20200 ((x + 2) ^ c₁ + x)) |c₄ e|
      ((x + 2) ^ c₁ + x)| ≤ (x + 2) ^ c := ⟨_, le_rfl, fun e l => ⟨PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred s₁, abs_eq_lem_1518 abs_lt_lem_418 (l.trans h0) s₁ s₂ (s₃ e l) (s₄ e l) s₅⟩⟩
  refine ⟨c, s₀, fun D D' r r' M M' w w' z z' Δ β β' lam h_step_hyp_60558 B L ν hn hn' hM hM' constantZero h_eq_hyp_7516 h_lt_hyp_206 E E' la la' => ?_⟩
  have en : deriv_eq_zero_lem D ≤ n := ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn
  clear s₀ s₁ s₂ s₃ s₄ s₅ h0 abs_lt_lem_418
  obtain ⟨h1, h2⟩ := hc (deriv_eq_zero_lem D) (((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn)
  obtain ⟨Q, A, q, d, l⟩ := mvpoly_poly_le_of_submodule_lem D r M w z Δ hn hM E β lam B constantZero (exp_le_lem_62 la (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨Q', A', q', d', l'⟩ := mvpoly_poly_le_of_submodule_lem D' r' M' w' z' Δ hn' hM' E' β' h_step_hyp_60558 B constantZero (exp_le_lem_62 la' (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨cd, k⟩ := ex polynomial_rings_prop_lem_342 la.1
  obtain ⟨h_step_hyp_36872, k'⟩ := ex polynomial_rings_prop_lem_342 la'.1
  have p0 : 0 ≤ Real.log (L * ν) := by exact_mod_cast Real.log_natCast_nonneg (L * ν)
  have p1 : ((L * ν : ℕ) : ℝ) = Real.exp (Real.log (L * ν)) := by rw [Real.exp_log (by positivity), Nat.cast_mul]
  generalize Real.log (L * ν) = u at *
  have CoreArithmeticNs646 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have p2 : (Δ + B + 2) ^ c₁ ≤ (Δ + B + u + 2) ^ c₁ := pow_le_pow_left₀ (by positivity) (by linarith) _
  have core_arithmetic_ne_zero_lem_70 : 0 ≤ (Δ + B + 2) ^ c₁ := by positivity
  replace h2 := (le_abs_self _).trans (h2 (Δ + B + u) (by positivity))
  generalize (Δ + B + 2) ^ c₁ = B₁ at *
  obtain ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ : B₁ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧ Δ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧
    u ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) := ⟨by linarith, by linarith, by linarith⟩
  generalize (Δ + B + u + 2) ^ c₁ + (Δ + B + u) = Y at *
  have IsWittSubspaceLtPred50 : ∀ {a : ℕ}, a ≤ Δ → (a : ℝ) ≤ Y := fun h => (Nat.cast_le.2 h).trans y2
  have h_eventually_hyp_96 : MatrixLinearNs612 Y (L * ν) := ⟨p0.trans h_val_hyp_172, p1.trans_le (Real.exp_le_exp.2 h_val_hyp_172)⟩
  have h_eq_hyp_5448 : ((Q + Q' : ℕ) : ℝ) ≤ Y + Y := (Nat.cast_add _ _).trans_le (add_le_add (l.d0.2.2.trans core_arithmetic_le_lem_1694) (l'.d0.2.2.trans core_arithmetic_le_lem_1694))
  have coreArithmeticDef_2608 := IsWittSubspaceLtPred50 (le_self_add.trans E.pos.2.2.2.2)
  have h_eq_hyp_3122 := IsWittSubspaceLtPred50 (le_self_add.trans E'.pos.2.2.2.2)
  have h_step_hyp_39538 : ∀ a : ℕ, ((a * w : ℕ) : ℝ) ≤ a * Y := fun a => (Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left coreArithmeticDef_2608 a.cast_nonneg)
  have x1 : MatrixLinearNs612 (mvpoly_poly_eq_lem_1986 (deriv_eq_zero_lem D) Y) _ := ((h_eventually_hyp_96.le (Nat.le_mul_of_pos_left ν h_eq_hyp_7516)).mul ((MatrixLinearNs612.computable_abs_exists_lem h_eq_hyp_5448).pow ((Nat.cast_succ r').trans_le
    (add_le_add_left (IsWittSubspaceLtPred50 (le_add_self.trans E'.pos.2.2.2.2)) 1)))).pow (h_step_hyp_39538 _)
  have core_arithmetic_le_lem_5742 : MatrixLinearNs612 (polynomial_rings_eq_lem_4406 c₂ (c₃ (deriv_eq_zero_lem D)) h_step_hyp_20200 Y) _ := ((MatrixLinearNs612.convexMeasureDef_16 h_eq_hyp_5448).add (((((MatrixLinearNs612.convexMeasureDef_16 y2).add ((MatrixLinearNs612.convexMeasureDef_16 (IsWittSubspaceLtPred50 hM')).mul ((MatrixLinearNs612.convexMeasureDef_16 (IsWittSubspaceLtPred50 hM)).mul
    (h_eventually_hyp_96.le (Nat.le_mul_of_pos_right L h_lt_hyp_206))))).add (.convexMeasureDef_16 coreArithmeticDef_2608)).IsCoreArithmeticEqPred2.pow le_rfl).IsCoreArithmeticEqPred2.pow le_rfl)).IsCoreArithmeticEqPred2.pow (h_step_hyp_39538 _)
  have matrix_linear_mem_lem_1776 := x1.1
  have matrix_linear_ne_zero_lem_38 := core_arithmetic_le_lem_5742.1
  have matrix_linear_mem_lem_616 := h_eventually_hyp_96.1
  have polynomialRingsDef_754 := abs_nonneg (c₄ (deriv_eq_zero_lem D))
  refine ⟨_, ?_, MatrixLinearNs852.mono (MatrixLinearNs852.mul (MatrixLinearNs852.pow (MatrixLinearNs852.mul x1.IsAbsMvpolyPolyEqZeroPred l.d0.2.1) w') (MatrixLinearNs852.pow l'.d0.2.1 w)) (.trans ?_ h2), fun π J T co i =>
    artin_galois_eq_lem_3634 (artin_galois_prop_lem_1532 derivDef_58 k k' E E' (pt _ en) (cl _ en) rk l l' (dvd_mul_left _ M') (Nat.pow_pos (Nat.succ_pos _)) (fun a y f v _ e => e ▸
      (IsMvpolyPolyCoeffNeZeroPred D' r' M' w' z' Δ hn' hM' E' A' _ w a y l'.lin.1 (Nat.mul_pos E'.pos.2.1 (Nat.mul_pos E.pos.2.1 h_eq_hyp_7516)) (dvd_mul_right _ _) f v).2.2)
      rfl x1 core_arithmetic_le_lem_5742 T co i) (.trans ?_ h2)⟩
  · exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.pow_pos (Nat.mul_pos h_lt_hyp_206 (Nat.pow_pos (Nat.factorial_pos _)))).ne')
      l.d0.1)) (pow_ne_zero _ l'.d0.1)
  · exact (add_le_add (mul_le_mul h_eq_hyp_3122 (by linarith) (by linarith) matrix_linear_mem_lem_616) (mul_le_mul coreArithmeticDef_2608 core_arithmetic_le_lem_1694 core_arithmetic_ne_zero_lem_70 matrix_linear_mem_lem_616)).trans
      ((le_add_of_nonneg_right (mul_nonneg polynomialRingsDef_754 matrix_linear_mem_lem_616)).trans (le_add_of_nonneg_right (mul_nonneg matrix_linear_mem_lem_616 matrix_linear_mem_lem_616)))
  · exact add_le_add (add_le_add (add_le_add (mul_le_mul h_eq_hyp_3122 (by linarith) (by linarith) matrix_linear_mem_lem_616) (mul_le_mul coreArithmeticDef_2608 core_arithmetic_le_lem_1694 core_arithmetic_ne_zero_lem_70 matrix_linear_mem_lem_616))
      (mul_le_mul (le_abs_self _) coreArithmeticDef_2608 w.cast_nonneg polynomialRingsDef_754)) (mul_le_mul coreArithmeticDef_2608 core_arithmetic_le_lem_1694 core_arithmetic_ne_zero_lem_70 matrix_linear_mem_lem_616)
end PureShimura.PolynomialRingsNs1568.H.X
