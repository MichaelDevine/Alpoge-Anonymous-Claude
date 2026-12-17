module

public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasureIntegralTendsto6

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824.AuxNs3976

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256

theorem aux_le_lem_7753 {𝔏 : Type*} [aux_sym_7861 𝔏] {x y : aux_sym_6440 𝔏} {ρ c : ℝ} (hρ : 0 ≤ ρ)
    (hx : aux_sym_740 x ρ) (hy : y.aux_sym_181 = 0) (hc : ∀ a, aux_sym_6129 y (aux_sym_6440.aux_sym_294 (x.step a)).aux_sym_2728 ≤ c) :
    aux_sym_6129 y x ≤ 2 * ρ * c := by
  have aux_sym_2202 : ∀ a, aux_sym_6129 (aux_sym_6440.aux_sym_294 (x.step a)) y ≤ c := by
    intro a
    have h1 := hc a
    rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_12527, hy, mul_zero, add_zero] at h1
    rwa [aux_sym_876]
  rw [aux_sym_876, aux_sym_6440.integral_eq_lem_85 hρ hx.1 hx.2 y, hy, mul_zero, zero_add]
  have hle : (-ρ) ≤ ρ := by linarith
  calc ∫ a in -ρ..ρ, aux_sym_6129 (aux_sym_6440.aux_sym_294 (x.step a)) y ≤ ∫ _a in -ρ..ρ, c :=
        intervalIntegral.integral_mono_on hle (aux_sym_6440.measure_lem_19 x y (-ρ) ρ)
          intervalIntegrable_const fun a _ => aux_sym_2202 a
    _ = 2 * ρ * c := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

end aux_sym_10207.AuxNs1824.AuxNs3976
