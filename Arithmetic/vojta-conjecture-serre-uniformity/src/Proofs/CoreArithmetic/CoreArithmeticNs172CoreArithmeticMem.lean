module
public import Proofs.MatrixLinear.CoreArithmeticNs172CombinatoricsGraphNs372
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart33
public import Proofs.PolynomialRings.CoreArithmeticNs172PrimeZmodEq
public import Proofs.CoreArithmetic.CorollariesNormLtPred6
public import Proofs.CoreArithmetic.CorollariesCoeffNormEq
public import Proofs.CoreArithmetic.CorollariesDiscrProd2
public import Proofs.AbelianHeights.CoreArithmeticNs172AbelianHeightsLe
public import Proofs.CoreArithmetic.CoreArithmeticNs172ZmodEqPrime
public import Proofs.CoreArithmetic.CoreArithmeticNs172ZmodEq674

@[expose] public section

namespace Corollaries.CoreArithmeticNs172

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private lemma core_arithmetic_mem_of_coeff_lem {S : Subring ℂ} {φ : PowerSeries ℂ}
    (h : ∀ n, PowerSeries.coeff n φ ∈ S) : φ ∈ (PowerSeries.map S.subtype).range :=
  ⟨PowerSeries.mk fun n => ⟨PowerSeries.coeff n φ, h n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

private lemma coeff_mem_lem_134 {S : Subring ℂ} {φ : PowerSeries ℂ}
    (h : φ ∈ (PowerSeries.map S.subtype).range) (n : ℕ) : PowerSeries.coeff n φ ∈ S := by
  obtain ⟨ψ, rfl⟩ := h
  rw [PowerSeries.coeff_map]
  exact (PowerSeries.coeff n ψ).2

theorem coeff_exists_of_prime_zmod_lem_2 (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (β : PowerSeries ℂ) (r m : ℕ) (y : ℂ),
      (∀ n, PowerSeries.coeff n β ∈ matrixZmodPrimeDef p) ∧
      CoreArithmeticNs868 p (2 * p) (fun τ => (p : ℂ) ^ 24 * zmodDef_236 p a b τ) β ∧
      y ∈ matrixZmodPrimeDef p ∧ (∀ N < r, PowerSeries.coeff N β = 0) ∧
      PowerSeries.coeff r β * y = (p : ℂ) ^ m := by
  have hp : 0 < p := (matrix_linear_eq_lem_8250 p).pos
  set c : ℂ := -(4 * (π : ℂ) ^ 2) with h_step_hyp_13634
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  have hc : c ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ))
  set D := zmodDef_114 p a - zmodDef_114 p b with h_step_hyp_33764
  obtain ⟨d, core_arithmetic_exists_lem_828, hd⟩ := discr_eq_lem_12 p hp
  set mvpoly_poly_det_exists_lem_2 := PowerSeries.map (Int.castRingHom ℂ) d with h_step_hyp_47522
  have hS := ((abelian_heights_prop_of_prime_zmod_lem_16 p a ha).core_arithmetic_prop_lem_12 (abelian_heights_prop_of_prime_zmod_lem_16 p b hb)).sum_mem_lem_8 ((p : ℂ) ^ 2 / c)
  have h_step_hyp_30506 : PowerSeries.C ((p : ℂ) ^ 2 / c) *
      (PowerSeries.C c * zmodDef_114 p a - PowerSeries.C c * zmodDef_114 p b) =
      PowerSeries.C ((p : ℂ) ^ 2) * D := by
    rw [h_step_hyp_33764, ← mul_sub, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hc]
  rw [h_step_hyp_30506] at hS
  have hT := (hS.pow hp 12).mul hp (hd.mul hp hd)
  refine ⟨(PowerSeries.C ((p : ℂ) ^ 2) * D) ^ 12 * (mvpoly_poly_det_exists_lem_2 * mvpoly_poly_det_exists_lem_2), ?_⟩
  obtain ⟨r, m, y, hy, -, hz, hlead⟩ := coeff_exists_of_prime_zmod_lem p a b ha hb hab hab'
  obtain ⟨D', hD'⟩ := (PowerSeries.X_pow_dvd_iff (n := r) (φ := D)).2 hz
  have h_eq_hyp_3238 : PowerSeries.coeff r D = PowerSeries.constantCoeff D' := by
    rw [hD', ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_X_pow_mul D' r 0,
      zero_add]
  have h_step_hyp_12426 : PowerSeries.constantCoeff mvpoly_poly_det_exists_lem_2 = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_step_hyp_47522, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, core_arithmetic_exists_lem_828, map_one]
  set G := (PowerSeries.C ((p : ℂ) ^ 2) * D') ^ 12 * (mvpoly_poly_det_exists_lem_2 * mvpoly_poly_det_exists_lem_2) with h_step_hyp_34592
  have hβ : (PowerSeries.C ((p : ℂ) ^ 2) * D) ^ 12 * (mvpoly_poly_det_exists_lem_2 * mvpoly_poly_det_exists_lem_2) = PowerSeries.X ^ (12 * r) * G := by
    rw [hD', h_step_hyp_34592]
    ring
  have h_mem_hyp_980 : mvpoly_poly_det_exists_lem_2 ∈ (PowerSeries.map (matrixZmodPrimeDef p).subtype).range :=
    core_arithmetic_mem_of_coeff_lem fun n => by
      rw [h_step_hyp_47522, PowerSeries.coeff_map]
      exact intCast_mem _ _
  have h_step_hyp_54006 :
      PowerSeries.C ((p : ℂ) ^ 2) * D ∈ (PowerSeries.map (matrixZmodPrimeDef p).subtype).range :=
    core_arithmetic_mem_of_coeff_lem fun n => by
      rw [PowerSeries.coeff_C_mul]
      exact coeff_mem_of_prime_zmod_lem p a b ha hb n
  refine ⟨12 * r, 24 + 12 * m, y ^ 12,
    coeff_mem_lem_134 (mul_mem (pow_mem h_step_hyp_54006 12) (mul_mem h_mem_hyp_980 h_mem_hyp_980)), ?_,
    pow_mem hy 12, fun N hN => ?_, ?_⟩
  · convert hT using 2
    · ring
    · rename_i τ
      have hΔ := ModularForm.discriminant_ne_zero τ
      simp only [zmodDef_236, discr_eq_lem_68, h_step_hyp_13634]
      field_simp
      ring
  · rw [hβ, PowerSeries.coeff_X_pow_mul']
    simp [show ¬12 * r ≤ N by omega]
  · have hX := PowerSeries.coeff_X_pow_mul G (12 * r) 0
    rw [zero_add] at hX
    rw [hβ, hX, PowerSeries.coeff_zero_eq_constantCoeff_apply, h_step_hyp_34592]
    simp only [map_mul, map_pow, PowerSeries.constantCoeff_C, h_step_hyp_12426, mul_one, ← h_eq_hyp_3238]
    calc _ = ((p : ℂ) ^ 2 * (PowerSeries.coeff r D * y)) ^ 12 := by ring
      _ = _ := by rw [show PowerSeries.coeff r D * y = (p : ℂ) ^ m from hlead]; ring

end Corollaries.CoreArithmeticNs172
