module
public import Proofs.CoreArithmetic.MatrixLinearNs12SumZmodZmod

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries Real Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace CoreArithmeticNs3158

theorem core_arithmetic_eq_lem_21484 (z : ℂ) :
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

theorem core_arithmetic_eq_of_prime_zmod_lem {p n s k : ℕ} [hp : Fact p.Prime] (h_le_hyp_12504 : 20 ≤ p) (ht : IsPrimeZmodDvdPred p n s k)
    (N : ℤ) (hN : N ≡ 2 * n [ZMOD 48]) (x : Fin 3 → ZMod p) (hx : (N : ZMod p) = x ⬝ᵥ x) :
    Complex.exp (2 * π * Complex.I * N / (48 * p)) * Complex.exp (2 * π * Complex.I / 24) ^ s = primeZmodZmodDef_2 (x ⬝ᵥ x) := by
  have h_le_hyp_4810 : (48 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 48 := by
      have : ((48 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      exact (ZMod.natCast_eq_zero_iff 48 p).mp this
    have hle : p ≤ 48 := Nat.le_of_dvd (by norm_num) hd
    have hpr := hp.out
    interval_cases p <;> first | omega | norm_num at hpr
  obtain ⟨w, hw⟩ : ∃ w : ℤ, (48 : ZMod p) * w = 1 :=
    ⟨((48 : ZMod p)⁻¹).val, by simp [mul_inv_cancel₀ h_le_hyp_4810]⟩
  obtain ⟨u, hu⟩ : (p : ℤ) ∣ 48 * w - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hw, sub_self]
  obtain ⟨j, hj⟩ : (48 : ℤ) ∣ N - 2 * n := (Int.ModEq.dvd hN.symm)
  obtain ⟨t, h_ne_hyp_304⟩ : ∃ t : ℕ, n + s * p = 24 * t := by
    obtain ⟨hn, h_dvd_hyp_98, hc⟩ := ht
    have h3 : (n + s * p) % 3 = 0 := by
      rcases hc with ⟨hp3, rfl, -⟩ | ⟨hp3, rfl, -⟩ <;>
        rcases hn with rfl | rfl | rfl | rfl <;> omega
    have h_eq_hyp_8048 : (n + s * p) % 8 = 0 := by
      rcases hc with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> omega
    exact ⟨(n + s * p) / 24, by omega⟩
  have hinv : (48 : ZMod p)⁻¹ = (w : ZMod p) := inv_eq_of_mul_eq_one_right hw
  have hchar : primeZmodZmodDef_2 (x ⬝ᵥ x) = Complex.exp (2 * π * Complex.I * ((w * N : ℤ) : ℂ) / p) := by
    rw [primeZmodZmodDef_2, ← hx, hinv, ← Int.cast_mul, ZMod.stdAddChar_coe]
  rw [hchar, ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(u * t - 2 * s * w + j * u), ?_⟩
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hu' : (48 * w - 1 : ℂ) = p * u := by exact_mod_cast hu
  have hj' : (N : ℂ) - 2 * n = 48 * j := by exact_mod_cast hj
  have ht' : (n : ℂ) + s * p = 24 * t := by exact_mod_cast h_ne_hyp_304
  push_cast
  field_simp
  linear_combination 24 * (-((N : ℂ) + 2 * p * s) * hu' - p * u * hj' - 2 * p * u * ht')

end CoreArithmeticNs3158

open CoreArithmeticNs3158 in
theorem core_arithmetic_eq_lem_5558 : IsPrimeZmodLePred2 := by
  intro p n s k _ κ h_le_hyp_12504 ht hκ τ x
  have hT : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [modular_T_smul, coe_vadd]
    push_cast
    ring
  have hden : denom ModularGroup.T τ = 1 := by simp [denom, ModularGroup.coe_T]
  rw [ModularForm.SL_slash_apply, hden, _root_.one_zpow, mul_one]
  simp only [contDef_28, matrixDef_484]
  rw [hT, core_arithmetic_eq_lem_21484, mul_pow, ← mul_assoc, ← mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
  congr 1
  congr 1
  funext v
  split_ifs with core_arithmetic_eq_lem_15176
  · by_cases h0 : κ v = 0
    · simp [h0]
    have absDef_164 : v ⬝ᵥ v ≡ 2 * n [ZMOD 48] := by
      have hsq := hκ.1 v
      split_ifs at hsq with hc
      · exact hc.2
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp hsq) h0
    have hx : (((v ⬝ᵥ v : ℤ)) : ZMod p) = x ⬝ᵥ x := by
      subst core_arithmetic_eq_lem_15176
      simp [dotProduct]
    rw [← core_arithmetic_eq_of_prime_zmod_lem h_le_hyp_12504 ht _ absDef_164 x hx]
    have hsplit : Complex.exp (2 * π * Complex.I * ((τ : ℂ) + 1) * ((v ⬝ᵥ v : ℤ) : ℂ) / (48 * p)) =
        Complex.exp (2 * π * Complex.I * τ * ((v ⬝ᵥ v : ℤ) : ℂ) / (48 * p)) *
          Complex.exp (2 * π * Complex.I * ((v ⬝ᵥ v : ℤ) : ℂ) / (48 * p)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hsplit]
    ring
  · simp

end Arithmetic2.Variants.MatrixLinearNs12
