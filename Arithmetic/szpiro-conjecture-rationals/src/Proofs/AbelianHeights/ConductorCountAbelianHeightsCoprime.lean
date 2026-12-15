module

public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782 WeierstrassCurve

private theorem abelian_heights_prop_of_coprime_lem {A B A' B' d n : ℤ} (h_step_hyp_26672 : IsPrimeDvdPred4 A' B')
    (hcop : IsCoprime d n) (h4 : d ^ 4 * A = n ^ 4 * A') (core_arithmetic_eq_lem_23628 : d ^ 6 * B = n ^ 6 * B') :
    IsUnit d := by
  rw [Int.isUnit_iff_natAbs_eq]
  by_contra hd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
  have h_eq_hyp_2734 : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hpd
  have hpn : IsCoprime (p : ℤ) n := hcop.of_isCoprime_of_dvd_left h_eq_hyp_2734
  refine h_step_hyp_26672 p hp ⟨(hpn.pow (m := 4) (n := 4)).dvd_of_dvd_mul_left ?_,
    (hpn.pow (m := 6) (n := 6)).dvd_of_dvd_mul_left ?_⟩
  · rw [← h4]; exact (pow_dvd_pow_of_dvd h_eq_hyp_2734 4).mul_right A
  · rw [← core_arithmetic_eq_lem_23628]; exact (pow_dvd_pow_of_dvd h_eq_hyp_2734 6).mul_right B

private theorem abelian_heights_eq_lem_40 {d : ℤ} (hd : IsUnit d) : d ^ 4 = 1 := by
  rw [show d ^ 4 = (d ^ 2) ^ 2 by ring, Int.isUnit_sq hd, one_pow]

private theorem abelian_heights_eq_lem_958 {d : ℤ} (hd : IsUnit d) : d ^ 6 = 1 := by
  rw [show d ^ 6 = (d ^ 2) ^ 3 by ring, Int.isUnit_sq hd, one_pow]

private theorem abelian_heights_eq_lem_472 {A B A' B' : ℤ} (h_step_hyp_26672 : IsPrimeDvdPred4 A B)
    (h_deg_eq_hyp : IsPrimeDvdPred4 A' B') (C : VariableChange ℚ)
    (hC : C • abelianHeightsDef_798 A' B' = abelianHeightsDef_798 A B) : A = A' ∧ B = B' := by
  have h₁ := congrArg WeierstrassCurve.a₁ hC
  have h₂ := congrArg WeierstrassCurve.a₂ hC
  have h₃ := congrArg WeierstrassCurve.a₃ hC
  have h₄ := congrArg WeierstrassCurve.a₄ hC
  have h₆ := congrArg WeierstrassCurve.a₆ hC
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, abelianHeightsDef_798] at h₁ h₂ h₃ h₄ h₆
  have hu : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  have hs : C.s = 0 := by simpa [hu] using h₁
  have hr : C.r = 0 := by simpa [hu, hs] using h₂
  have ht : C.t = 0 := by simpa [hu, hr] using h₃
  set v : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hA : (A : ℚ) = v ^ 4 * A' := by simpa [hr, hs, ht] using h₄.symm
  have hB : (B : ℚ) = v ^ 6 * B' := by simpa [hr, hs, ht] using h₆.symm
  have core_arithmetic_eq_lem_15176 : v * v.den = v.num := Rat.mul_den_eq_num v
  have h4 : (v.den : ℤ) ^ 4 * A = v.num ^ 4 * A' := by
    have : (v.den : ℚ) ^ 4 * A = (v.num : ℚ) ^ 4 * A' := by
      rw [hA, ← core_arithmetic_eq_lem_15176]; ring
    exact_mod_cast this
  have core_arithmetic_eq_lem_23628 : (v.den : ℤ) ^ 6 * B = v.num ^ 6 * B' := by
    have : (v.den : ℚ) ^ 6 * B = (v.num : ℚ) ^ 6 * B' := by
      rw [hB, ← core_arithmetic_eq_lem_15176]; ring
    exact_mod_cast this
  have hcop : IsCoprime (v.den : ℤ) v.num :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using v.reduced.symm.gcd_eq_one)
  have hd := abelian_heights_prop_of_coprime_lem h_deg_eq_hyp hcop h4 core_arithmetic_eq_lem_23628
  have hn := abelian_heights_prop_of_coprime_lem h_step_hyp_26672 hcop.symm h4.symm core_arithmetic_eq_lem_23628.symm
  rw [abelian_heights_eq_lem_40 hd, abelian_heights_eq_lem_40 hn] at h4
  rw [abelian_heights_eq_lem_958 hd, abelian_heights_eq_lem_958 hn] at core_arithmetic_eq_lem_23628
  exact ⟨by simpa using h4, by simpa using core_arithmetic_eq_lem_23628⟩

theorem abelian_heights_eq_lem_1112 : IsWittSubspaceEqPred260 := by
  intro A B A' B' h_step_hyp_26672 h_deg_eq_hyp h
  obtain ⟨C, hC⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
  exact abelian_heights_eq_lem_472 h_step_hyp_26672 h_deg_eq_hyp C hC

end Corollaries.ConductorCount
