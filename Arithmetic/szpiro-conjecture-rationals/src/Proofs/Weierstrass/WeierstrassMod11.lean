module

public import Proofs.Weierstrass.WeierstrassPrime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509 WeierstrassCurve

private theorem aux_lem_10781 {A B A' B' d n : ℤ} (h_step_23599 : aux_sym_1463 A' B')
    (hcop : IsCoprime d n) (h4 : d ^ 4 * A = n ^ 4 * A') (aux_sym_10106 : d ^ 6 * B = n ^ 6 * B') :
    IsUnit d := by
  rw [Int.isUnit_iff_natAbs_eq]
  by_contra hd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
  have h_step_15704 : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hpd
  have hpn : IsCoprime (p : ℤ) n := hcop.of_isCoprime_of_dvd_left h_step_15704
  refine h_step_23599 p hp ⟨(hpn.pow (m := 4) (n := 4)).dvd_of_dvd_mul_left ?_,
    (hpn.pow (m := 6) (n := 6)).dvd_of_dvd_mul_left ?_⟩
  · rw [← h4]; exact (pow_dvd_pow_of_dvd h_step_15704 4).mul_right A
  · rw [← aux_sym_10106]; exact (pow_dvd_pow_of_dvd h_step_15704 6).mul_right B

private theorem aux_eq_lem_382 {d : ℤ} (hd : IsUnit d) : d ^ 4 = 1 := by
  rw [show d ^ 4 = (d ^ 2) ^ 2 by ring, Int.isUnit_sq hd, one_pow]

private theorem aux_eq_lem_4851 {d : ℤ} (hd : IsUnit d) : d ^ 6 = 1 := by
  rw [show d ^ 6 = (d ^ 2) ^ 3 by ring, Int.isUnit_sq hd, one_pow]

private theorem aux_eq_lem_2633 {A B A' B' : ℤ} (h_step_23599 : aux_sym_1463 A B)
    (h_step_30032 : aux_sym_1463 A' B') (C : VariableChange ℚ)
    (hC : C • weierstrassDef_71 A' B' = weierstrassDef_71 A B) : A = A' ∧ B = B' := by
  have h₁ := congrArg WeierstrassCurve.a₁ hC
  have h₂ := congrArg WeierstrassCurve.a₂ hC
  have h₃ := congrArg WeierstrassCurve.a₃ hC
  have h₄ := congrArg WeierstrassCurve.a₄ hC
  have h₆ := congrArg WeierstrassCurve.a₆ hC
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, weierstrassDef_71] at h₁ h₂ h₃ h₄ h₆
  have hu : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  have hs : C.s = 0 := by simpa [hu] using h₁
  have hr : C.r = 0 := by simpa [hu, hs] using h₂
  have ht : C.t = 0 := by simpa [hu, hr] using h₃
  set v : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hA : (A : ℚ) = v ^ 4 * A' := by simpa [hr, hs, ht] using h₄.symm
  have hB : (B : ℚ) = v ^ 6 * B' := by simpa [hr, hs, ht] using h₆.symm
  have aux_sym_6589 : v * v.den = v.num := Rat.mul_den_eq_num v
  have h4 : (v.den : ℤ) ^ 4 * A = v.num ^ 4 * A' := by
    have : (v.den : ℚ) ^ 4 * A = (v.num : ℚ) ^ 4 * A' := by
      rw [hA, ← aux_sym_6589]; ring
    exact_mod_cast this
  have aux_sym_10106 : (v.den : ℤ) ^ 6 * B = v.num ^ 6 * B' := by
    have : (v.den : ℚ) ^ 6 * B = (v.num : ℚ) ^ 6 * B' := by
      rw [hB, ← aux_sym_6589]; ring
    exact_mod_cast this
  have hcop : IsCoprime (v.den : ℤ) v.num :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using v.reduced.symm.gcd_eq_one)
  have hd := aux_lem_10781 h_step_30032 hcop h4 aux_sym_10106
  have hn := aux_lem_10781 h_step_23599 hcop.symm h4.symm aux_sym_10106.symm
  rw [aux_eq_lem_382 hd, aux_eq_lem_382 hn] at h4
  rw [aux_eq_lem_4851 hd, aux_eq_lem_4851 hn] at aux_sym_10106
  exact ⟨by simpa using h4, by simpa using aux_sym_10106⟩

theorem aux_lem_11318 : auxDef_2284 := by
  intro A B A' B' h_step_23599 h_step_30032 h
  obtain ⟨C, hC⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
  exact aux_eq_lem_2633 h_step_23599 h_step_30032 C hC

end AuxNs3019.AuxNs531
