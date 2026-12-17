module
public import Proofs.Matrix.MatrixDetRingHomDefs
public import Proofs.Complex.ComplexEq2
public import Proofs.MvPolynomial.MvpolyMatrixDet166
public import Proofs.PowerSeries.PowerSeriesComplexNorm
public import Proofs.PowerSeries.PowerSeriesComplexDeriv2
public import Proofs.PowerSeries.PowerSeriesComplexAnalytic2
public import Proofs.Weierstrass.WeierstrassPowerSeriesZmodLe2
public import Proofs.PowerSeries.PowerSeriesSubringZmod4
public import Proofs.PowerSeries.PowerSeriesSubringZmodEq2

@[expose] public section

namespace AuxNs3019.AuxNs345

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private lemma power_series_mem_of_subring_complex_lem {S : Subring ℂ} {φ : PowerSeries ℂ}
    (h : ∀ n, PowerSeries.coeff n φ ∈ S) : φ ∈ (PowerSeries.map S.subtype).range :=
  ⟨PowerSeries.mk fun n => ⟨PowerSeries.coeff n φ, h n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

private lemma power_series_coeff_mem_of_subring_lem {S : Subring ℂ} {φ : PowerSeries ℂ}
    (h : φ ∈ (PowerSeries.map S.subtype).range) (n : ℕ) : PowerSeries.coeff n φ ∈ S := by
  obtain ⟨ψ, rfl⟩ := h
  rw [PowerSeries.coeff_map]
  exact (PowerSeries.coeff n ψ).2

theorem power_series_complex_eq_zero_of_zmod_lem_2 (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (β : PowerSeries ℂ) (r m : ℕ) (y : ℂ),
      (∀ n, PowerSeries.coeff n β ∈ aux_sym_540 p) ∧
      AuxNs1619 p (2 * p) (fun τ => (p : ℂ) ^ 24 * zmodComplexDef_13 p a b τ) β ∧
      y ∈ aux_sym_540 p ∧ (∀ N < r, PowerSeries.coeff N β = 0) ∧
      PowerSeries.coeff r β * y = (p : ℂ) ^ m := by
  have hp : 0 < p := (aux_lem_19523 p).pos
  set c : ℂ := -(4 * (π : ℂ) ^ 2) with h_step_12036
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  have hc : c ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ))
  set D := powerSeriesZmodComplexDef p a - powerSeriesZmodComplexDef p b with h_step_29743
  obtain ⟨d, aux_sym_6653, hd⟩ := power_series_complex_eq_lem p hp
  set aux_sym_4684 := PowerSeries.map (Int.castRingHom ℂ) d with h_step_42018
  have hS := ((power_series_complex_of_zmod_lem p a ha).aux_sym_60 (power_series_complex_of_zmod_lem p b hb)).aux_lem_188 ((p : ℂ) ^ 2 / c)
  have h_step_26927 : PowerSeries.C ((p : ℂ) ^ 2 / c) *
      (PowerSeries.C c * powerSeriesZmodComplexDef p a - PowerSeries.C c * powerSeriesZmodComplexDef p b) =
      PowerSeries.C ((p : ℂ) ^ 2) * D := by
    rw [h_step_29743, ← mul_sub, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hc]
  rw [h_step_26927] at hS
  have hT := (hS.pow hp 12).mul hp (hd.mul hp hd)
  refine ⟨(PowerSeries.C ((p : ℂ) ^ 2) * D) ^ 12 * (aux_sym_4684 * aux_sym_4684), ?_⟩
  obtain ⟨r, m, y, hy, -, hz, hlead⟩ := power_series_complex_eq_zero_of_zmod_lem p a b ha hb hab hab'
  obtain ⟨D', hD'⟩ := (PowerSeries.X_pow_dvd_iff (n := r) (φ := D)).2 hz
  have h_step_18472 : PowerSeries.coeff r D = PowerSeries.constantCoeff D' := by
    rw [hD', ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_X_pow_mul D' r 0,
      zero_add]
  have h_step_10968 : PowerSeries.constantCoeff aux_sym_4684 = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_step_42018, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, aux_sym_6653, map_one]
  set G := (PowerSeries.C ((p : ℂ) ^ 2) * D') ^ 12 * (aux_sym_4684 * aux_sym_4684) with h_step_30488
  have hβ : (PowerSeries.C ((p : ℂ) ^ 2) * D) ^ 12 * (aux_sym_4684 * aux_sym_4684) = PowerSeries.X ^ (12 * r) * G := by
    rw [hD', h_step_30488]
    ring
  have h_step_12169 : aux_sym_4684 ∈ (PowerSeries.map (aux_sym_540 p).subtype).range :=
    power_series_mem_of_subring_complex_lem fun n => by
      rw [h_step_42018, PowerSeries.coeff_map]
      exact intCast_mem _ _
  have h_step_47799 :
      PowerSeries.C ((p : ℂ) ^ 2) * D ∈ (PowerSeries.map (aux_sym_540 p).subtype).range :=
    power_series_mem_of_subring_complex_lem fun n => by
      rw [PowerSeries.coeff_C_mul]
      exact power_series_complex_mem_of_zmod_lem p a b ha hb n
  refine ⟨12 * r, 24 + 12 * m, y ^ 12,
    power_series_coeff_mem_of_subring_lem (mul_mem (pow_mem h_step_47799 12) (mul_mem h_step_12169 h_step_12169)), ?_,
    pow_mem hy 12, fun N hN => ?_, ?_⟩
  · convert hT using 2
    · ring
    · rename_i τ
      have hΔ := ModularForm.discriminant_ne_zero τ
      simp only [zmodComplexDef_13, complex_eq_lem_548, h_step_12036]
      field_simp
      ring
  · rw [hβ, PowerSeries.coeff_X_pow_mul']
    simp [show ¬12 * r ≤ N by omega]
  · have hX := PowerSeries.coeff_X_pow_mul G (12 * r) 0
    rw [zero_add] at hX
    rw [hβ, hX, PowerSeries.coeff_zero_eq_constantCoeff_apply, h_step_30488]
    simp only [map_mul, map_pow, PowerSeries.constantCoeff_C, h_step_10968, mul_one, ← h_step_18472]
    calc _ = ((p : ℂ) ^ 2 * (PowerSeries.coeff r D * y)) ^ 12 := by ring
      _ = _ := by rw [show PowerSeries.coeff r D * y = (p : ℂ) ^ m from hlead]; ring

end AuxNs3019.AuxNs345
