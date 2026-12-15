module
public import Proofs.PolynomialRings.CoreArithmeticNs3868PolynomialRingsExists
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic3864

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open CoreArithmeticNs3868

private theorem core_arithmetic_lt_lem_356 {L L' : ℕ → ℕ} {g : ℕ} (hL : 0 < L g) (hL' : 0 < L' g) :
    0 < polynomialRingsDef_924 L L' g :=
  Nat.mul_pos two_pos (Nat.lcm_pos (by norm_num) (Nat.lcm_pos hL hL'))

private theorem core_arithmetic_dvd_lem_114 {L L' : ℕ → ℕ} {g M : ℕ}
    (h : polynomialRingsDef_924 L L' g ∣ M) :
    2 ∣ M ∧ 4 ∣ M ∧ L g ∣ M ∧ L' g ∣ M := by
  have hl : Nat.lcm 4 (Nat.lcm (L g) (L' g)) ∣ M := Dvd.dvd.trans (Dvd.intro_left 2 rfl) h
  have h_finrank_le_hyp_46 : Nat.lcm (L g) (L' g) ∣ M := (Nat.dvd_lcm_right _ _).trans hl
  exact ⟨(Dvd.intro _ rfl).trans h, (Nat.dvd_lcm_left _ _).trans hl,
    (Nat.dvd_lcm_left _ _).trans h_finrank_le_hyp_46, (Nat.dvd_lcm_right _ _).trans h_finrank_le_hyp_46⟩

theorem core_arithmetic_eq_lem_18180 : IsPolynomialRingsEqPred74 := by
  intro h_step_hyp_20926 hprime h_step_hyp_28724 h_le_hyp_5604 L L' hB hS g
  obtain ⟨hdesc, h_step_hyp_26878⟩ := core_arithmetic_lt_lem_756 matrix_linear_eq_lem_8836
    polynomial_rings_eq_lem_3014 polynomial_rings_eq_lem_1430 matrix_linear_eq_lem_2120
    inj_eq_lem_40 ideal_eq_lem_102
    (fun g M => core_arithmetic_eq_lem_12016 (g := g) (M := M)) matrix_linear_eq_lem_2664
    fourier_eq_lem (fun g M => abs_eq_lem_1494 (g := g) (M := M))
    submodule_eq_lem_86 polynomial_rings_eq_lem_7190 mvpoly_poly_abs_eq_lem_38
  refine ⟨core_arithmetic_lt_lem_356 (hB g).1 (hS g).1, fun M hM hdvd => ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact polynomial_rings_eq_lem_3276 M hM
  obtain ⟨h_step_hyp_43548, h4, h_eq_hyp_5348, h_finrank_le_hyp_170⟩ := core_arithmetic_dvd_lem_114 hdvd
  have h2 : 2 ≤ M := Nat.le_of_dvd hM h_step_hyp_43548
  exact polynomial_rings_eq_lem_1214 polynomial_rings_eq_lem_656 hprime h_step_hyp_28724
    polynomial_rings_exists_lem_462 polynomial_rings_eq_lem_7202 g M hM hg h2 h_step_hyp_43548
    (h_step_hyp_20926 core_arithmetic_eq_lem_3090 core_arithmetic_eq_lem_8952 h_le_hyp_5604 core_arithmetic_eq_lem_6294 g M hM h4
      ((hB g).2 M hM h_eq_hyp_5348) ((hS g).2 M hM h_finrank_le_hyp_170)
      (matrix_linear_eq_lem_6644 core_arithmetic_eq_lem_22248 g M hM (hdesc g M)
        (h_step_hyp_26878 g M hM)))

end Arithmetic2.AbelianHeights
