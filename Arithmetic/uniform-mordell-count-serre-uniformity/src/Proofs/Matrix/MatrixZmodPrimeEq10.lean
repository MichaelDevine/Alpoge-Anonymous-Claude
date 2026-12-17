module
public import Proofs.Matrix.MatrixZmodPrime16

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 Real Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace MatrixZmodNs4

theorem complex_exp_eq_lem_35 (z : ℂ) :
    ModularForm.eta (z + 1) = Complex.exp (2 * π * Complex.I / 24) * ModularForm.eta z := by
  have hq : ∀ m : ℕ, ModularForm.eta_q m (z + 1) = ModularForm.eta_q m z := by
    intro m
    rw [ModularForm.eta_q_eq_pow, ModularForm.eta_q_eq_pow, mul_add, mul_one, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  simp only [ModularForm.eta, hq, Function.Periodic.qParam]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem complex_exp_eq_of_zmod_lem {p n s k : ℕ} [hp : Fact p.Prime] (h_step_44895 : 20 ≤ p) (ht : auxDef_9115 p n s k)
    (N : ℤ) (hN : N ≡ 2 * n [ZMOD 48]) (x : Fin 3 → ZMod p) (hx : (N : ZMod p) = x ⬝ᵥ x) :
    Complex.exp (2 * π * Complex.I * N / (48 * p)) * Complex.exp (2 * π * Complex.I / 24) ^ s = zmodComplexDef_9 (x ⬝ᵥ x) := by
  have h_step_17377 : (48 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 48 := by
      have : ((48 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      exact (ZMod.natCast_eq_zero_iff 48 p).mp this
    have hle : p ≤ 48 := Nat.le_of_dvd (by norm_num) hd
    have hpr := hp.out
    interval_cases p <;> first | omega | norm_num at hpr
  obtain ⟨w, hw⟩ : ∃ w : ℤ, (48 : ZMod p) * w = 1 :=
    ⟨((48 : ZMod p)⁻¹).val, by simp [mul_inv_cancel₀ h_step_17377]⟩
  obtain ⟨u, hu⟩ : (p : ℤ) ∣ 48 * w - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hw, sub_self]
  obtain ⟨j, hj⟩ : (48 : ℤ) ∣ N - 2 * n := (Int.ModEq.dvd hN.symm)
  obtain ⟨t, h_step_36891⟩ : ∃ t : ℕ, n + s * p = 24 * t := by
    obtain ⟨hn, h_step_21241, hc⟩ := ht
    have h3 : (n + s * p) % 3 = 0 := by
      rcases hc with ⟨hp3, rfl, -⟩ | ⟨hp3, rfl, -⟩ <;>
        rcases hn with rfl | rfl | rfl | rfl <;> omega
    have h_step_46257 : (n + s * p) % 8 = 0 := by
      rcases hc with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> omega
    exact ⟨(n + s * p) / 24, by omega⟩
  have hinv : (48 : ZMod p)⁻¹ = (w : ZMod p) := inv_eq_of_mul_eq_one_right hw
  have hchar : zmodComplexDef_9 (x ⬝ᵥ x) = Complex.exp (2 * π * Complex.I * ((w * N : ℤ) : ℂ) / p) := by
    rw [zmodComplexDef_9, ← hx, hinv, ← Int.cast_mul, ZMod.stdAddChar_coe]
  rw [hchar, ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(u * t - 2 * s * w + j * u), ?_⟩
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hu' : (48 * w - 1 : ℂ) = p * u := by exact_mod_cast hu
  have hj' : (N : ℂ) - 2 * n = 48 * j := by exact_mod_cast hj
  have ht' : (n : ℂ) + s * p = 24 * t := by exact_mod_cast h_step_36891
  push_cast
  field_simp
  linear_combination 24 * (-((N : ℂ) + 2 * p * s) * hu' - p * u * hj' - 2 * p * u * ht')

end MatrixZmodNs4

open MatrixZmodNs4 in
theorem aux_lem_7184 : zmodPrimeDef_8 := by
  intro p n s k _ κ h_step_44895 ht hκ τ x
  have hT : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [modular_T_smul, coe_vadd]
    push_cast
    ring
  have hden : denom ModularGroup.T τ = 1 := by simp [denom, ModularGroup.coe_T]
  rw [ModularForm.SL_slash_apply, hden, _root_.one_zpow, mul_one]
  simp only [aux_sym_4133, aux_sym_5297]
  rw [hT, complex_exp_eq_lem_35, mul_pow, ← mul_assoc, ← mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
  congr 1
  congr 1
  funext v
  split_ifs with aux_sym_6589
  · by_cases h0 : κ v = 0
    · simp [h0]
    have aux_sym_3024 : v ⬝ᵥ v ≡ 2 * n [ZMOD 48] := by
      have hsq := hκ.1 v
      split_ifs at hsq with hc
      · exact hc.2
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp hsq) h0
    have hx : (((v ⬝ᵥ v : ℤ)) : ZMod p) = x ⬝ᵥ x := by
      subst aux_sym_6589
      simp [dotProduct]
    rw [← complex_exp_eq_of_zmod_lem h_step_44895 ht _ aux_sym_3024 x hx]
    have hsplit : Complex.exp (2 * π * Complex.I * ((τ : ℂ) + 1) * ((v ⬝ᵥ v : ℤ) : ℂ) / (48 * p)) =
        Complex.exp (2 * π * Complex.I * τ * ((v ⬝ᵥ v : ℤ) : ℂ) / (48 * p)) *
          Complex.exp (2 * π * Complex.I * ((v ⬝ᵥ v : ℤ) : ℂ) / (48 * p)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hsplit]
    ring
  · simp

end aux_sym_5167.AuxNs105.aux_sym_66
