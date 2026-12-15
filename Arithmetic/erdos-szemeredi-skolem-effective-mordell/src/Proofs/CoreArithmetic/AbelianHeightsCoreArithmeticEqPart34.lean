module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsLt

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Complex

private lemma core_arithmetic_eq_lem_6806 (M : ℕ) :
    IsPolynomialRingsLtPred52 M 1 = exp (2 * Real.pi * I / ((M ^ 2 : ℕ) : ℂ)) := by
  simp [IsPolynomialRingsLtPred52]

private lemma core_arithmetic_prop_lem_3208 {M : ℕ} (hM : 0 < M) :
    IsPrimitiveRoot (IsPolynomialRingsLtPred52 M 1) (M ^ 2) := by
  rw [core_arithmetic_eq_lem_6806]
  exact isPrimitiveRoot_exp _ (pow_ne_zero 2 hM.ne')

private lemma core_arithmetic_eq_lem_11704 {M : ℕ} (hM : 0 < M) {L : Type} [Field L] (i : L →+* ℂ)
    {h_step_hyp_11688 : L} (h_norm_hyp_150 : IsPrimitiveRoot h_step_hyp_11688 (M ^ 2)) :
    ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2) ∧ i ζ = IsPolynomialRingsLtPred52 M 1 := by
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have hi : IsPrimitiveRoot (i h_step_hyp_11688) (M ^ 2) := h_norm_hyp_150.map_of_injective i.injective
  obtain ⟨j, -, hj⟩ :=
    hi.eq_pow_of_pow_eq_one (core_arithmetic_prop_lem_3208 hM).pow_eq_one
  have mvpoly_poly_coeff_eq_lem_106 : i (h_step_hyp_11688 ^ j) = IsPolynomialRingsLtPred52 M 1 := by rw [map_pow, hj]
  refine ⟨h_step_hyp_11688 ^ j, ?_, mvpoly_poly_coeff_eq_lem_106⟩
  refine IsPrimitiveRoot.of_map_of_injective (f := i) ?_ i.injective
  rw [mvpoly_poly_coeff_eq_lem_106]
  exact core_arithmetic_prop_lem_3208 hM

private lemma coprime_eq_lem_8 {M : ℕ} (hM : 0 < M) {z : ℂ}
    (hz : IsPrimitiveRoot z (M ^ 2)) :
    ∃ k : ℕ, Nat.Coprime k M ∧ z = IsPolynomialRingsLtPred52 M k := by
  obtain ⟨k, -, hk, h_step_hyp_56120⟩ := (isPrimitiveRoot_iff z (M ^ 2) (pow_ne_zero 2 hM.ne')).1 hz
  refine ⟨k, Nat.Coprime.coprime_dvd_right (dvd_pow_self M two_ne_zero) hk, ?_⟩
  rw [← h_step_hyp_56120, IsPolynomialRingsLtPred52, mul_div_assoc]

theorem core_arithmetic_eq_lem_11892 : IsCoprimeExistsPred22 := by
  intro M hM L _ i s ⟨h_step_hyp_11688, h_norm_hyp_150⟩
  obtain ⟨ζ, hζ, h_step_hyp_34728⟩ := core_arithmetic_eq_lem_11704 hM i h_norm_hyp_150
  obtain ⟨k, hk, h_step_hyp_61890⟩ := coprime_eq_lem_8 hM (hζ.map_of_injective s.injective)
  refine ⟨⟨ζ, h_step_hyp_34728⟩, k, hk, fun ζ' hζ' => ?_⟩
  rw [i.injective (hζ'.trans h_step_hyp_34728.symm), h_step_hyp_61890]

end Arithmetic2.AbelianHeights
