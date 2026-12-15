module
public import Proofs.MatrixLinear.RothMvpolyPoly1302
public import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem witt_eq_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]
    (w : WittVector p R) (c : ℕ) :
    ∃ z : WittVector p R, (WittVector.verschiebung w) ^ c = (⇑WittVector.verschiebung)^[c] z := by
  induction c with
  | zero => exact ⟨1, by simp⟩
  | succ c ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(⇑WittVector.frobenius)^[1] z * (⇑WittVector.frobenius)^[c] w, ?_⟩
    rw [pow_succ, hz]
    have h1 : WittVector.verschiebung w = (⇑WittVector.verschiebung)^[1] w := rfl
    rw [h1, WittVector.iterate_verschiebung_mul]

theorem witt_subspace_eq_lem_1166 : IsIdealPrimeCoeffLePred := by
  intro p _ ι _ _ dep i i' e j hj h_le_hyp_13486
  set x₀ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep := X (⟨(i, 0), lt_of_le_of_lt (Nat.zero_le j) hj⟩ : ConvexMeasureNs106 dep) with hx₀
  set U := threeSiteGhzOrWittVar p dep (MatrixLinearNs370.AlgClosureLoc6 p) i with hU
  set U' := threeSiteGhzOrWittVar p dep (MatrixLinearNs370.AlgClosureLoc6 p) i' with hU'
  set a := WittVector.teichmuller p x₀ with ha
  set b := U - a with hb
  have h_le_hyp_6554 : U.coeff 0 = x₀ := by
    simp [hU, threeSiteGhzOrWittVar, WittVector.coeff_mk, lt_of_le_of_lt (Nat.zero_le j) hj, hx₀]
  have polynomial_rings_eq_lem_496 : ∀ k < 1, b.coeff k = 0 := by
    intro k hk
    obtain rfl : k = 0 := by omega
    have h := WittVector.add_coeff_zero b a
    rw [hb, sub_add_cancel, h_le_hyp_6554, ha, WittVector.teichmuller_coeff_zero] at h
    rw [hb]
    linear_combination -h
  have h_step_hyp_40382 : b = WittVector.verschiebung (b.shift 1) := WittVector.eq_iterate_verschiebung polynomial_rings_eq_lem_496
  obtain ⟨z, hz⟩ := witt_eq_of_prime_lem_8 (b.shift 1) (j + 1)
  have h_le_hyp_12414 : WittVector.truncate (j + 1) b ^ (j + 1) = 0 := by
    rw [← map_pow, h_step_hyp_40382, hz]
    exact (WittVector.mem_ker_truncate (j + 1) _).2 fun k hk =>
      WittVector.iterate_verschiebung_coeff_eq_zero _ hk
  have hmem : WittVector.truncate (j + 1) U ^ e ∈
      Ideal.span {WittVector.truncate (j + 1) a ^ (e - j)} := by
    have hsplit : WittVector.truncate (j + 1) U =
        WittVector.truncate (j + 1) a + WittVector.truncate (j + 1) b := by
      rw [← map_add, hb, add_sub_cancel]
    have hk : e - j + (j + 1) ≤ e + 1 := by omega
    have hb' : WittVector.truncate (j + 1) b ^ (j + 1) ∈
        Ideal.span {WittVector.truncate (j + 1) a ^ (e - j)} := by
      rw [h_le_hyp_12414]; exact Ideal.zero_mem _
    rw [hsplit]
    exact Ideal.add_pow_mem_of_pow_mem_of_le _ (Ideal.subset_span rfl) hb' hk
  obtain ⟨Y, hY⟩ := Ideal.mem_span_singleton'.1 hmem
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := WittVector.truncate_surjective (p := p) (n := j + 1) (R := CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep) (Y * WittVector.truncate (j + 1) U')
  have key : WittVector.truncate (j + 1) (U ^ e * U') = WittVector.truncate (j + 1) (a ^ (e - j) * Z) := by
    rw [map_mul, map_mul, map_pow, map_pow, ← hY, IsConvexMeasureExistsPred82]; ring
  have hc : (U ^ e * U').coeff j = (a ^ (e - j) * Z).coeff j := by
    have h := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
    simpa only [WittVector.coeff_truncate] using h
  rw [hc, ha, ← map_pow, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 ⟨1, ?_⟩)
  rw [mul_one, ← pow_mul]

end Arithmetic2.Roth
