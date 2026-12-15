import Proofs.MatrixLinear.UIdealIdeal
import Proofs.CoreArithmetic.CoreArithmeticNs3844CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs3844
open Matrix Complex MatrixLinearNs2372.ComplexAnalyticNs108 MatrixLinearNs2372.CoreArithmeticNs4000

theorem core_arithmetic_prop_of_sum_lem_48 {g h : ℕ} (h0 : 0 < h) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (a b c d y : ArtinGaloisFramesNs g)
    (e : a + b + c + d + (2 : ℤ) • y = 0) : 2 ^ g * (coreArithmeticDef_854 h τ a * coreArithmeticDef_854 h τ b * coreArithmeticDef_854 h τ c * coreArithmeticDef_854 h τ d) =
    ∑ m : artinGaloisDef_1040 g → Fin 2, coreArithmeticDef_2886 h (4 * h ^ 2 * 0 + 2 * h * coreArithmeticDef_62 y (coreArithmeticDef_20 m)) * (coreArithmeticDef_854 h τ (a + y + (h : ℤ) • coreArithmeticDef_20 m) *
      coreArithmeticDef_854 h τ (b + y + (h : ℤ) • coreArithmeticDef_20 m) * coreArithmeticDef_854 h τ (c + y + (h : ℤ) • coreArithmeticDef_20 m) * coreArithmeticDef_854 h τ (d + y + (h : ℤ) • coreArithmeticDef_20 m)) := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a, coreArithmeticDef_854 h τ a = artinGaloisDef_1422 τ ((2 * h : ℂ)⁻¹ • submoduleDef_248 a) := fun a => (core_arithmetic_eq_lem_11898 τ a _).trans (by push_cast; rfl)
  have v : ∀ a m : ArtinGaloisFramesNs g, (2 * h : ℂ)⁻¹ • submoduleDef_248 (a + (h : ℤ) • m) = (2 * h : ℂ)⁻¹ • submoduleDef_248 a + (2 : ℂ)⁻¹ • submoduleDef_248 m := fun a m => by
    rw [map_add, matrix_eq_lem_2930, smul_add, smul_smul]; congr 2; push_cast; field_simp
  · simp only [u, v]
    simp only [map_add, smul_add]
    rw [core_arithmetic_prop_of_sum_lem_62 hτ (y := (2 * h : ℂ)⁻¹ • submoduleDef_248 y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [complex_analytic_eq_lem_218, core_arithmetic_ne_zero_lem_88, coreArithmeticDef_2886]; congr 1; push_cast; field_simp; ring

theorem artin_galois_eq_lem_6108 {h : ℕ} (h0 : 0 < h) (n : ℤ) : ∃ k : ℕ, coreArithmeticDef_2886 h n = hasDerivDef_8 (2 * h) ^ k := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n (show (8 * h ^ 2 : ℤ) ≠ 0 by positivity))
  refine ⟨k, ?_⟩
  rw [← Int.emod_add_mul_ediv n (8 * h ^ 2), hk, coreArithmeticDef_2886, hasDerivDef_8, ex, ex, ← exp_nat_mul, exp_eq_exp_iff_exists_int]
  refine ⟨n / (8 * h ^ 2), ?_⟩
  generalize n / (8 * h ^ 2) = q
  push_cast
  field_simp
  ring

end MatrixLinearNs2372.CoreArithmeticNs3844

namespace CoreArithmeticNs1418.U.CoreArithmeticNs1416
open MatrixLinearNs2372 MatrixLinearNs2372.ComplexAnalyticNs108 MatrixLinearNs2372.CoreArithmeticNs3844

theorem conjecture_proved_entry : CoreArithmeticNs1416 := by
  rintro g _ _ h0 ⟨f, rfl⟩ ⟨t, rfl⟩
  have t0 := Nat.pos_of_mul_pos_left h0
  have linear_recurrence_eq_lem_96 : 0 < f := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right h0)
  refine ⟨fun c => ⟨fun i => ⟨c i * t, Nat.mul_lt_mul_of_pos_right (c i).2 t0⟩, fun τ => congrArg (mvpolyPolyDef_720 τ)
    (funext fun i => by push_cast; field_simp)⟩, ?_⟩
  rw [mul_assoc]
  have h0 := Nat.mul_pos linear_recurrence_eq_lem_96 t0
  generalize f * t = h at h0
  intro x
  have p : (0 : ℤ) < 2 * h := by positivity
  have nu : ∀ τ (c : MatrixLinearNs1568 g (2 * h)), matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (2 * h) τ c = coreArithmeticDef_854 h τ fun i => (c i : ℕ) := fun τ c =>
    congrArg (mvpolyPolyDef_720 τ) (funext fun i => by push_cast; rfl)
  have dec : ∀ w : ArtinGaloisFramesNs g, ∃ (r : MatrixLinearNs1568 g (2 * h)) (n : ArtinGaloisFramesNs g), w = (fun i => ((r i : ℕ) : ℤ)) + (2 * h : ℤ) • n := fun w =>
    ⟨fun i => ⟨(w i % (2 * h)).toNat, by have := Int.emod_lt_of_pos (w i) p; omega⟩, fun i => w i / (2 * h),
      funext fun i => by simp [Int.emod_nonneg _ p.ne', Int.emod_add_mul_ediv]⟩
  let a : ArtinGaloisFramesNs g := fun i => (x i : ℕ)
  choose r n e using fun m => dec (a + a + (h : ℤ) • coreArithmeticDef_20 m)
  choose k hk using artin_galois_eq_lem_6108 h0
  refine ⟨fun m => k (4 * h ^ 2 * 0 + 2 * h * coreArithmeticDef_62 a (coreArithmeticDef_20 m)) + k (4 * h ^ 2 * sumDef_8 (n m) + 2 * h * coreArithmeticDef_62 (n m) fun i =>
    (r m i : ℕ)), r, fun m i => ⟨m i * f, Nat.mul_lt_mul_of_pos_right (m i).2 linear_recurrence_eq_lem_96⟩, fun τ hτ => ?_⟩
  have S := (core_arithmetic_ne_zero_lem_474 g h h0 τ hτ).1
  have := core_arithmetic_prop_of_sum_lem_48 h0 hτ a (-a) (-a) (-a) a (by rw [two_smul]; abel)
  rw [S.even] at this
  refine (congrArg _ (by rw [nu]; ring)).trans (this.trans (Finset.sum_congr rfl fun m _ => ?_))
  rw [e, S.convex_measure_exists_lem_240, neg_add_cancel, zero_add, pow_add, ← hk, ← hk, nu, show coreArithmeticDef_854 h τ ((h : ℤ) • coreArithmeticDef_20 m) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (2 * f) τ
    fun i => ⟨m i * f, Nat.mul_lt_mul_of_pos_right (m i).2 linear_recurrence_eq_lem_96⟩ from congrArg (mvpolyPolyDef_720 τ) (funext fun i => by
      simp only [coreArithmeticDef_20, Pi.smul_apply, smul_eq_mul]; push_cast; field_simp)]
  ring

end CoreArithmeticNs1418.U.CoreArithmeticNs1416
