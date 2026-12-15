import Proofs.CoreArithmetic.PolynomialRingsNs78CoreArithmeticNs2530
import Proofs.PolynomialRings.QPolynomialRingsLog
import Proofs.MatrixLinear.TMatrixLinearNs1734

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.MatrixLinearNs1772.Q
open Matrix Complex PureShimura.Z.ConvexMeasureSitesNs
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred CombinatoricsGraphNs12 CombinatoricsGraphNs186 CoreArithmeticNs86 Le CoreArithmeticNs6 CoreArithmeticNs40 PolynomialRingsNs988 ComplexAnalyticNs64 deriv_eq_zero_lem)
open CoreArithmeticNs3740 (ArtinGaloisNs72)
open W.LinearRecurrenceNs124 (exp_norm_le_lem_38)
open PolynomialRingsNs606 (MatrixLinearNs898 IsLogExistsPred14)
open PureShimura.PolynomialRingsNs1568.T
variable {D₀ D : PolynomialRingsNs280} {S : WittSubspaceNs1120} {n c : ℕ} {r : PolynomialRingsNs280 → ℕ → ℕ} {z : ∀ D M, IsPolynomialRingsEqPred490 D.n ℝ → Fin (r D M) → ℂ}
theorem core_arithmetic_exists_of_det_lem_4 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (s0 : IsPolynomialRingsNeZeroPred D₀) (_ : c ≤ submoduleAbsDef_18) (kl : (matrix_linear_mem_lem_2370 D₀.L ℤ).det.natAbs ≤ PureShimuraBounds.A 6 submoduleAbsDef_18)
    (hasDerivDef_8 : PureShimuraBounds.PolynomialRingsNs78.IsCoreArithmeticExistsPred276 S D₀ ((PureShimuraBounds.PolynomialRingsNs78.det_le_lem_16 D₀ + 5) ^ c) submoduleAbsDef_18 (z D₀ 3)) (h : PureShimuraBounds.PolynomialRingsNs78.coreArithmeticDef_1976 S D₀ (n + D₀.n) c r z) : ∃ c ≤ PureShimuraBounds.A 30 submoduleAbsDef_18, PureShimuraBounds.PolynomialRingsNs78.coreArithmeticDef_2258 S D₀ n c := by
  replace h := fun D ι X a b c d => h D ι X 3 a b c three_pos dvd_rfl d
  obtain ⟨c₀, -⟩ := matrix_linear_le_lem_368 D₀
  have matrix_linear_eq_lem_4104 := det_le_lem_26 (D := D₀)
  obtain ⟨w₀, e0, z0, -⟩ := (h D₀ 1 _ s0 (by omega) matrix_linear_eq_lem_4104 (by omega)).1
  obtain ⟨ρ, d₀, k, _, IsCoreArithmeticExistsPred468, d0, -, linear_recurrence_eq_lem_476, t0, -⟩ := hasDerivDef_8 _ e0
  obtain ⟨b, _, hb⟩ : ∃ b ≤ submoduleAbsDef_18, (submoduleAbsDef_18 : ℝ) ≤ b := ⟨_, le_rfl, le_rfl⟩
  clear hasDerivDef_8
  generalize (matrix_linear_mem_lem_2370 D₀.L ℤ).det.natAbs = a at matrix_linear_eq_lem_4104 e0 kl
  have : w₀ ≤ PureShimuraBounds.A 9 submoduleAbsDef_18 := (le_self_add.trans e0.pos.2.2.2.2).trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  have tensorPower : ∀ (X : ℕ) (L : ℝ), 0 ≤ L → ((k + w₀ + b : ℕ) + 1) * ((X + (a + 3) : ℕ) + L + 2) ^ c ≤
      (X + L + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X L l =>
    le_of_eq_of_le (by push_cast; ring) (matrix_linear_le_lem_1514 (le_add_of_nonneg_left (by positivity)) (a + 3) _ c)
  have suppCoeffSumDef_2 : ∀ X : ℕ, (k + w₀ + b + 1) * (X + (a + 3) + 2) ^ c ≤ (X + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X => by
    have := tensorPower X 0 le_rfl
    rw [add_zero, add_zero] at this
    exact_mod_cast this
  refine ⟨k + w₀ + b + (a + 3 + 1) * c, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun D ι X s l complexAnalyticDef_134 => ?_⟩
  obtain ⟨⟨w, e1, matrix_linear_mem_lem_1776, ch⟩, h3⟩ := h D ι (X + (a + 3)) s (by omega) (det_lt_lem_14 complexAnalyticDef_134 (by omega) (by omega)) (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D₀ 1 3 s0 (det_lt_lem_14 matrix_linear_eq_lem_4104 (by omega) (by omega)) three_pos dvd_rfl (by omega)
  refine ⟨_, w, _, core_arithmetic_le_lem_3348 e1 ((Nat.le_mul_of_pos_left _ (by omega)).trans (suppCoeffSumDef_2 X)), matrix_linear_mem_lem_1776, fun Ξ q => ?_, w₁ * k, w₂ * w₀,
    le_trans (by nlinarith [Nat.zero_le (w₁ * (w₀ + b + 1)), Nat.zero_le (w₂ * (k + b + 1))])
      ((Nat.mul_le_mul_left _ lw).trans (suppCoeffSumDef_2 X)), fun N α h_step_hyp_29682 dα MatrixLinearNs996 => ?_⟩
  · have convexMeasureDef_642 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact (ch Ξ q).imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ a => ⟨exp_le_lem_670 a.1 ((le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (tensorPower X _ convexMeasureDef_642)), a.2⟩
  obtain ⟨d, d1, -, h3⟩ := h3 N MatrixLinearNs996
  obtain ⟨j, hj, t1, t2⟩ := h3 α (det_lt_lem_14 h_step_hyp_29682 le_rfl (by omega)) dα
  have convexMeasureDef_642 := Real.log_natCast_nonneg N
  refine ⟨⟨h_step_hyp_29682.2.2.1, h_step_hyp_29682.2.2.2.1⟩, mul_pos p1 linear_recurrence_eq_lem_476, mul_pos p2 z0.1, by positivity,
    fun x => d₀ ^ w₂ * (ρ ^ w₂ * (d * j x ^ w₁)) ^ k, (CombinatoricsGraphNs1064.P.polynomial_rings_iff_lem_422 c₀).2 (((((((CombinatoricsGraphNs1064.P.polynomial_rings_iff_lem_422 c₀).1 hj).pow w₁).const_mul
      d).const_mul _).pow k).const_mul _), fun x q => mul_ne_zero (pow_ne_zero _ d0)
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ IsCoreArithmeticExistsPred468) (mul_ne_zero d1 (pow_ne_zero _ fun e => ?_)))),
    fun i => artin_galois_eq_lem_3634 (matrix_linear_eq_lem_598 (t1 i) t0 linear_recurrence_eq_lem_476 z0.1) (le_trans ?_ (tensorPower X _ convexMeasureDef_642)) fun x _ => ?_⟩
  · obtain ⟨i, n⟩ := Function.ne_iff.1 (core_arithmetic_eq_lem_22044 e0 q)
    have := (polynomial_rings_prop_lem_1936 (t2 i) q).2 (.refl ℂ)
    rw [e, zero_smul, show (RingEquiv.refl ℂ) ∘ (0 : Fin (r D 3) → ℂ) = 0 from rfl, norm_zero, zero_pow p1.ne', mul_zero] at this
    exact mul_ne_zero d1 (pow_ne_zero _ n) (norm_le_zero_iff.1 this)
  · have : (w₂ : ℝ) ≤ ((X + (a + 3) : ℕ) + Real.log N + 2) ^ c := le_trans (by exact_mod_cast le_add_self.trans lw)
      (pow_le_pow_left₀ (a := ((X + (a + 3) : ℕ) : ℝ) + 2) (by positivity) (by linarith) c)
    generalize (((X + (a + 3) : ℕ) : ℝ) + Real.log N + 2) ^ c = T at this
    push_cast
    linarith [mul_le_mul_of_nonneg_left hb w₂.cast_nonneg, mul_le_mul_of_nonneg_right this b.cast_nonneg,
      mul_nonneg (by positivity : (0 : ℝ) ≤ w₀ + 1) (w₂.cast_nonneg.trans this)]
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring
theorem core_arithmetic_exists_of_det_lem {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (s0 : IsPolynomialRingsNeZeroPred D) (_ : c ≤ submoduleAbsDef_18) (kl : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ≤ PureShimuraBounds.A 6 submoduleAbsDef_18)
    (hasDerivDef_8 : PureShimuraBounds.PolynomialRingsNs78.IsCoreArithmeticExistsPred276 S D ((PureShimuraBounds.PolynomialRingsNs78.det_le_lem_16 D + 5) ^ c) submoduleAbsDef_18 (z D 3)) (h : PureShimuraBounds.PolynomialRingsNs78.coreArithmeticDef_1976 S D (n + D.n) c r z) : ∃ c ≤ PureShimuraBounds.A 30 submoduleAbsDef_18, PureShimuraBounds.PolynomialRingsNs78.IsLogExistsPred48 S D c := by
  obtain ⟨c₀, -⟩ := matrix_linear_le_lem_368 D
  have matrix_linear_eq_lem_4104 := det_le_lem_26 (D := D)
  obtain ⟨⟨w, e0, -⟩, h3⟩ := h D 1 _ 3 s0 (by omega) matrix_linear_eq_lem_4104 three_pos dvd_rfl (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D 1 3 s0 matrix_linear_eq_lem_4104 three_pos dvd_rfl (by omega)
  obtain ⟨ρ, d₀, k, _, IsCoreArithmeticExistsPred468, d0, mvpoly_poly_tot_deg_le_lem_236, linear_recurrence_eq_lem_476, t0⟩ := hasDerivDef_8 w e0
  obtain ⟨-, -, -, polynomial_rings_lt_lem_158, convexMeasureDef_642⟩ := e0.pos
  obtain ⟨ρ₁, e1⟩ := IsAlgClosed.exists_pow_nat_eq (ρ ^ w₂) p1
  have : w ≤ PureShimuraBounds.A 9 submoduleAbsDef_18 := (le_self_add.trans convexMeasureDef_642).trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  have : w₁ ≤ PureShimuraBounds.A 9 submoduleAbsDef_18 := (le_self_add.trans lw).trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  have : w₂ ≤ PureShimuraBounds.A 9 submoduleAbsDef_18 := (le_add_self.trans lw).trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  have : submoduleAbsDef_18 ≤ submoduleAbsDef_18 := le_rfl
  have kw := mul_pos linear_recurrence_eq_lem_476 polynomial_rings_lt_lem_158
  refine ⟨(k + w + (w * w₁ + k * w * w₂)) * ((w₁ + w₂ + (w + k * w)) * (w * submoduleAbsDef_18 + 1)) + (w + w * w₁ * k + k * w * w₂ * w) +
    ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3 + 1) * c, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, w, w * w₁ * k, k * w * w₂ * w, polynomial_rings_lt_lem_158, by positivity, by positivity,
    le_add_self.trans le_self_add, fun N MatrixLinearNs996 => ?_⟩
  obtain ⟨d, d1, cont_eq_lem_108, h3⟩ := h3 N MatrixLinearNs996
  have l1 := Real.log_natCast_nonneg N
  have f := matrix_linear_le_lem_1514 (t := Real.log N + 2) (by linarith) ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3) ((k + w + (w * w₁ + k * w * w₂)) *
    ((w₁ + w₂ + (w + k * w)) * (w * submoduleAbsDef_18 + 1)) + (w + w * w₁ * k + k * w * w₂ * w)) c
  rw [add_assoc _ (Real.log N), add_comm _ (Real.log N + 2)] at cont_eq_lem_108 h3
  have u : 1 ≤ (Real.log N + 2 + ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3 : ℕ)) ^ c := one_le_pow₀ (le_add_of_le_of_nonneg (by linarith) (Nat.cast_nonneg _))
  generalize (Real.log N + 2 + ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3 : ℕ)) ^ c = T at f cont_eq_lem_108 h3 u
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (w * submoduleAbsDef_18 + 1) * T := ⟨_, rfl⟩
  have abelianHeightsDef_260 : (1 : ℝ) ≤ w := Nat.one_le_cast.2 polynomial_rings_lt_lem_158
  have MatrixLinearNs1918 : (submoduleAbsDef_18 : ℝ) ≤ w * submoduleAbsDef_18 := le_mul_of_one_le_left submoduleAbsDef_18.cast_nonneg abelianHeightsDef_260
  have WittSubspaceNs1172 : (w * submoduleAbsDef_18 : ℝ) ≤ B := hB ▸ (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity) u)
  have SchemesCurvesNs650 : T ≤ B := hB ▸ le_mul_of_one_le_left (by linarith) (le_add_of_nonneg_left (by positivity))
  have constantZero : 0 ≤ B := by linarith
  have CoreArithmeticNs626 : (submoduleAbsDef_18 : ℝ) ≤ (w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B := (MatrixLinearNs1918.trans WittSubspaceNs1172).trans (le_add_of_nonneg_of_le (by positivity)
    (le_mul_of_one_le_left constantZero (Nat.one_le_cast.2 (by omega))))
  have matrix_linear_mem_lem_1776 := W.MatrixLinearNs852.mono (W.MatrixLinearNs852.pow mvpoly_poly_tot_deg_le_lem_236 w) WittSubspaceNs1172
  have matrix_linear_ne_zero_lem_38 := W.MatrixLinearNs852.mono cont_eq_lem_108 SchemesCurvesNs650
  have matrix_linear_mem_lem_616 := W.MatrixLinearNs852.mul (W.MatrixLinearNs852.pow matrix_linear_mem_lem_1776 (w₁ + w₂)) (W.MatrixLinearNs852.pow matrix_linear_ne_zero_lem_38 (w + k * w))
  have polynomialRingsDef_754 := W.MatrixLinearNs852.mono mvpoly_poly_tot_deg_le_lem_236 CoreArithmeticNs626
  replace f := le_trans (a := (k + w : ℕ) * ((w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B) + (w * w₁ + k * w * w₂ : ℕ) *
    ((w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B)) (by
      rw [Nat.cast_add (_ * _) (w + _ + _), add_assoc, add_mul]
      exact le_add_of_le_of_nonneg (le_of_eq (by rw [hB]; push_cast; ring)) (by positivity)) f
  refine ⟨_, mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ d0)) (pow_ne_zero _ d1))) (pow_ne_zero _ d0),
    W.MatrixLinearNs852.mono (W.MatrixLinearNs852.mul (W.MatrixLinearNs852.pow matrix_linear_mem_lem_616 _) (W.MatrixLinearNs852.pow polynomialRingsDef_754 _)) f, fun α b dα => ?_⟩
  obtain ⟨j, hj, t⟩ := h3 α b dα
  have t1 : CoreArithmeticNs6 D.X B (d₀ ^ w) w (k * w) (fun y i => (S.C D).θ 3 (coreArithmeticDef_224 α y) i ^ w) fun y => ρ • z D 3 (coreArithmeticDef_224 α y) :=
    ⟨fun i => artin_galois_eq_lem_3634 (polynomial_rings_eq_lem_2402 (exp_norm_le_lem_38 _ _ Unit _ _ 0 _ _ _ _ 0 polynomial_rings_lt_lem_158 (t0.2 i)).2.2.1 b.2.2.2.1) WittSubspaceNs1172 fun _ _ => (mul_pow _ _ _).symm,
      fun i => artin_galois_eq_lem_3634 (polynomial_rings_eq_lem_2402 (exp_norm_le_lem_38 _ _ Unit _ _ 0 _ _ _ _ 0 polynomial_rings_lt_lem_158 (t0.1 i)).2.1 b.2.2.2.1) WittSubspaceNs1172 fun _ _ => by rw [mul_pow, pow_mul]⟩
  have t2 := matrix_linear_eq_lem_6332 t1 (σ := fun y => (ρ₁ / ρ * j y) ^ k) (τ := fun y => ρ₁ / ρ * j y) fun _ => (pow_mul _ _ _).symm
  rw [show (fun y => (ρ₁ / ρ * j y) • ρ • z D 3 (coreArithmeticDef_224 α y)) = fun y => ρ₁ • j y • z D 3 (coreArithmeticDef_224 α y) from funext fun y => by
    rw [smul_smul, smul_smul, mul_right_comm, div_mul_cancel₀ _ IsCoreArithmeticExistsPred468]] at t2
  exact ⟨_, (CombinatoricsGraphNs1064.P.polynomial_rings_iff_lem_422 c₀).2 ((((CombinatoricsGraphNs1064.P.polynomial_rings_iff_lem_422 c₀).1 hj).const_mul (ρ₁ / ρ)).pow k), matrix_linear_lt_lem_376 (matrix_linear_prop_lem_196 (matrix_linear_prop_lem_196 t2
    (matrix_linear_eq_lem_6332 (matrix_linear_lt_lem_376 t SchemesCurvesNs650) (σ := fun _ => ρ₁) (τ := fun _ => ρ) fun _ => e1) matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 polynomial_rings_lt_lem_158 kw p1 p2) (matrix_linear_lt_lem_376 t0 CoreArithmeticNs626) matrix_linear_mem_lem_616 polynomialRingsDef_754
      (mul_pos polynomial_rings_lt_lem_158 p1) (mul_pos kw p2) linear_recurrence_eq_lem_476 polynomial_rings_lt_lem_158) f⟩
theorem core_arithmetic_eq_lem_17522 (h : PureShimuraBounds.PolynomialRingsNs78.IsLogExistsPred48 S D c) : PureShimuraBounds.PolynomialRingsNs78.coreArithmeticDef_2650 S D (c + (0 + 1) * c) := fun y q η α N val_fld_3528 p hm deriv_norm_integral_le_lem_2 => by
  obtain ⟨e, w, w', e0, polynomial_rings_lt_lem_158, -, l, h⟩ := h
  obtain ⟨d, d0, -, h⟩ := h N deriv_norm_integral_le_lem_2.1
  have dα := core_arithmetic_dvd_lem_56 deriv_norm_integral_le_lem_2.1 (matrix_eq_lem_202.1 deriv_norm_integral_le_lem_2).2.2.1
  obtain ⟨j, -, t⟩ := h α (det_prop_lem_4 (ideal_prop_lem_46 hm deriv_norm_integral_le_lem_2.2.1) deriv_norm_integral_le_lem_2.1 dα) dα
  have convexMeasureDef_642 := Real.log_natCast_nonneg N
  obtain ⟨n0, s, s0, hs⟩ := matrix_linear_prop_lem_1910 t d0 polynomial_rings_lt_lem_158 (by positivity) q p
  obtain ⟨τ, a⟩ := IsAlgClosed.exists_pow_nat_eq (s * j y) e0
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 n0
  refine ⟨(polynomial_rings_eq_lem_3516 _).model.ne _ (hm.2 y q), τ, ne_zero_pow e0.ne' (a.trans_ne (mul_ne_zero s0 (left_ne_zero_of_mul n1))), fun i =>
    polynomial_rings_prop_of_mvpoly_poly_lem_1076 e0 (by positivity) ?_⟩
  rw [mul_pow, a, mul_assoc]
  refine W.MatrixLinearNs852.mono (hs i) (le_trans ?_ (matrix_linear_le_lem_1514 (by linarith) 0 c c))
  rw [Nat.cast_zero, add_zero, add_one_mul, add_comm]
  exact add_le_add (mul_le_mul (Nat.cast_le.2 (by omega)) (le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))) val_fld_3528
    c.cast_nonneg) (pow_le_pow_left₀ (by linarith) (by linarith) c)
theorem _root_.PureShimuraBounds.PolynomialRingsNs78.core_arithmetic_eq_lem_15206 (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (S : WittSubspaceNs1120) : PureShimuraBounds.PolynomialRingsNs78.CoreArithmeticNs1250 S := by
  rintro D n submoduleAbsDef_18 ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ abs_lt_lem_418 sz ⟨c, l, r, z, h, hasDerivDef_8⟩
  have k := core_arithmetic_exists_of_det_lem abs_lt_lem_418 matrix_linear_le_lem_368 s0 l (PureShimuraBounds.ArtinGaloisNs2270.det_le_lem_40 abs_lt_lem_418 sz) hasDerivDef_8 h
  exact ⟨core_arithmetic_exists_of_det_lem_4 abs_lt_lem_418 matrix_linear_le_lem_368 s0 l (PureShimuraBounds.ArtinGaloisNs2270.det_le_lem_40 abs_lt_lem_418 sz) hasDerivDef_8 h, k, k.elim fun c ⟨_, a⟩ => ⟨_, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, core_arithmetic_eq_lem_17522 a⟩⟩
end PureShimura.MatrixLinearNs1772.Q
