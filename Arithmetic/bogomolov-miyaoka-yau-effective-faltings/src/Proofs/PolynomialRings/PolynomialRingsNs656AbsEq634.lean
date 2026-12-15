import Proofs.PolynomialRings.PolynomialRingsNs656MvpolyPolyNe
noncomputable section
namespace Arithmetic2.EffectiveForm.PolynomialRingsNs656
open MvPolynomial CoreArithmeticNs3662 IsLocalRing

variable {K : Type} [Field K] [Algebra ℂ K]

theorem abs_eq_lem_634 (P : Place ℂ K) {a : K} (h : P.suppSumProdDef 1 a) : P.suppSumProdDef 0 a := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem polynomial_rings_prop_lem_956 (hC : LinearRecurrenceNs64) [MatrixLinearNs232 ℂ K] (P : Place ℂ K) (c : ℂ) :
    P.suppSumProdDef 0 (algebraMap ℂ K c) := by
  by_cases hc : c = 0
  · left; rw [hc, map_zero]
  · right; rw [hC.val_fld_270 ℂ K P c hc]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_680 (hC : LinearRecurrenceNs64) [MatrixLinearNs232 ℂ K] (P : Place ℂ K) {u v : K} (hu : P.suppSumProdDef 1 u)
    (core_arithmetic_eq_lem_15176 : P.suppSumProdDef 1 v) (f : MvPolynomial (Fin 2) ℂ) :
    P.suppSumProdDef 1 (aeval ![u, v] f - algebraMap ℂ K (constantCoeff f)) := by
  induction f using MvPolynomial.induction_on with
  | C a => left; simp
  | add p q hp hq =>
    have := hC.artinGaloisDef_482 ℂ K P 1 _ _ hp hq
    convert this using 1
    simp only [map_add]; ring
  | mul_X p n hp =>
    have hw : P.suppSumProdDef 1 (![u, v] n) := by fin_cases n <;> assumption
    have h0 : P.suppSumProdDef 0 (aeval ![u, v] p) := by
      have := hC.artinGaloisDef_482 ℂ K P 0 _ _ (abs_eq_lem_634 P hp) (polynomial_rings_prop_lem_956 hC P (constantCoeff p))
      simpa using this
    simp only [map_mul, aeval_X, constantCoeff_X, mul_zero, map_zero, sub_zero]
    by_cases ha : aeval ![u, v] p = 0
    · left; rw [ha, zero_mul]
    by_cases hw0 : ![u, v] n = 0
    · left; rw [hw0, mul_zero]
    right
    rw [hC.val_eq_lem_308 ℂ K P _ _ ha hw0]
    rcases h0 with h0 | h0
    · exact absurd h0 ha
    rcases hw with hw | hw
    · exact absurd hw hw0
    omega

theorem ideal_mem_lem_110 (P : Place ℂ K) {b : K} (hb : 1 ≤ P.nat_deg_exists_lem b) :
    ∃ h : b ∈ P.R, (⟨b, h⟩ : P.R) ∈ maximalIdeal P.R := by
  unfold Place.nat_deg_exists_lem at hb
  split_ifs at hb with h_step_hyp_29220
  · refine ⟨h_step_hyp_29220, ?_⟩
    set S := {n : ℕ | ∃ h : b ∈ P.R, (⟨b, h⟩ : P.R) ∈ (maximalIdeal P.R) ^ n}
    have hS : 1 ≤ sSup S := by exact_mod_cast hb
    have coeff_ne_zero_of_val_lem : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h] at hS
      simp at hS
    have supp_coeff_le_of_mvpoly_poly_lem_80 : BddAbove S := by
      by_contra h
      rw [Nat.sSup_of_not_bddAbove h] at hS
      omega
    obtain ⟨h, hm⟩ := Nat.sSup_mem coeff_ne_zero_of_val_lem supp_coeff_le_of_mvpoly_poly_lem_80
    exact Ideal.pow_le_self (by omega) hm
  · omega

theorem ideal_prop_lem_68 (P : Place ℂ K) {c : ℂ} (hc : c ≠ 0) :
    (⟨algebraMap ℂ K c, P.prop_fld_770 c⟩ : P.R) ∉ maximalIdeal P.R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, not_not]
  refine IsUnit.of_mul_eq_one (⟨algebraMap ℂ K c⁻¹, P.prop_fld_770 _⟩ : P.R) (Subtype.ext ?_)
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_inv₀]
  exact mul_inv_cancel₀ ((map_ne_zero_iff _ (algebraMap ℂ K).injective).2 hc)

theorem polynomial_rings_prop_of_ideal_lem_4 (hC : LinearRecurrenceNs64) [MatrixLinearNs232 ℂ K] (P : Place ℂ K) {w : K}
    (hw : ∃ h : w ∈ P.R, (⟨w, h⟩ : P.R) ∈ maximalIdeal P.R) : P.suppSumProdDef 1 w := by
  obtain ⟨hR, hm⟩ := hw
  have h1 := hC.val_fld_4816 ℂ K P w ((hC.val_fld_892 ℂ K P w).1 hR)
  by_cases hc : P.val w = 0
  · rwa [hc, map_zero, sub_zero] at h1
  exfalso
  rcases h1 with h1 | h1
  · apply ideal_prop_lem_68 P hc
    convert hm using 2
    rw [sub_eq_zero] at h1; exact h1.symm
  · obtain ⟨hb, artin_galois_exists_lem_376⟩ := ideal_mem_lem_110 P h1
    apply ideal_prop_lem_68 P hc
    have := (maximalIdeal P.R).sub_mem hm artin_galois_exists_lem_376
    convert this using 1
    ext; simp

theorem polynomial_rings_eq_zero_lem_328 (hC : LinearRecurrenceNs64) [MatrixLinearNs232 ℂ K] {u v : K} (P : Place ℂ K) (hu : P.suppSumProdDef 1 u)
    (core_arithmetic_eq_lem_15176 : P.suppSumProdDef 1 v) (D : ℕ) (y : ℕ × ℕ → ℂ) (h : aeval ![u, v] (matrix_linear_eq_of_mvpoly_poly_lem_274 D y) = 0) : y (0, 0) = 0 := by
  have := polynomial_rings_prop_of_mvpoly_poly_lem_680 hC P hu core_arithmetic_eq_lem_15176 (matrix_linear_eq_of_mvpoly_poly_lem_274 D y)
  rw [h, constantCoeff_eq, coeff_nat_deg_le_lem_106] at this
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_le, and_self, if_true, zero_sub] at this
  by_contra hc
  rcases this with h0 | h0
  · exact hc (by simpa using h0)
  · rw [← map_neg, hC.val_fld_270 ℂ K P _ (neg_ne_zero.2 hc)] at h0
    omega

end Arithmetic2.EffectiveForm.PolynomialRingsNs656
