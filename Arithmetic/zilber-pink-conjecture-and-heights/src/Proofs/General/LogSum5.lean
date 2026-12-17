module

public import Proofs.Measure.MeasureIntegrableIntegralLe53
public import Proofs.Measure.MeasureIntegrableIntegral102
public import Proofs.Measure.MeasureMatrixDetLe7
public import Proofs.Measure.MeasureIntegralNormEq2

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs263
open aux_sym_4249 aux_sym_4249.aux_sym_279

variable {A : aux_sym_279} (d : AuxNs273 A)

theorem aux_lem_27938 {C : ℝ} (hC : 96 ≤ C) : d.logDef_47 C := by
  intro y z δ R hδ hR aux_sym_10730 aux_sym_403 hy hz
  have hw : ∀ ℓ : Nat.Primes, |Real.log ℓ| ≤ 1 * Real.log ℓ := fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
  have hχ : ∀ S S' : A.M.Sub Unit, A.AuxNs457 S → A.AuxNs457 S' →
      d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.auxDef_9267 ℓ S S' - 4 ≤
        d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
    intro S S' hS hS'
    have := d.aux_lem_171 hS hS'
    simpa using this
  have hm := d.integral_log_le_lem_6 hδ hR aux_sym_10730 aux_sym_403 hy hz (fun S => d.deg S) (aux_eq_zero_lem_1012 d) (aux_eq_zero_lem_311 d)
    (fun ℓ => Real.log ℓ) 1 hw 4 (by norm_num) hχ
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key : 96 * (R * Real.log (2 * R / δ)) ≤ C * (R * Real.log (2 * R / δ)) :=
    mul_le_mul_of_nonneg_right hC hl
  unfold AuxNs273.logSumDef_11 AuxNs273.D
  nlinarith

end aux_sym_9833.AuxNs263
