import Proofs.MvPolynomial.MvpolyPolyMatrix4
import Proofs.General.AuxLemmas71
import Proofs.General.AuxModule3

namespace AuxNs4304

open AuxNs2092.K Matrix aux_sym_5167.aux_sym_6953 MvPolynomial

private theorem complex_of_matrix_option_lem {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (h : AuxNs1421 τ) (z : Fin g → ℂ)
    (f : Option (Fin g) → aux_sym_10374 g M) :
    detComplexOptionDef M f (τ, z) = matrixDetComplexDef_71 M τ z f / (2 * Real.pi * Complex.I) ^ g := by
  have e := det_mul_row (fun t : Option (Fin g) => t.elim (1 : ℂ) fun _ => (2 * Real.pi * Complex.I)⁻¹)
    (of fun s t : Option (Fin g) => t.elim (aux_sym_3667 M τ z (f s)) fun j =>
      fderiv ℂ (fun w => aux_sym_3667 M τ w (f s)) z (Pi.single j 1))
  rw [Fintype.prod_option] at e
  simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [div_eq_inv_mul, ← inv_pow, matrixDetComplexDef_71, ← e, detComplexOptionDef]
  congr 1
  ext s t
  cases t with
  | none => simp [complexDerivDef_40, complexDef_294]
  | some j =>
    have d := ((complex_deriv_lem_25 h (f s)) z).hasFDerivAt.hasLineDerivAt (Pi.single j 1)
    simp only [HasLineDerivAt, ← Pi.single_smul, smul_eq_mul, mul_one] at d
    simp only [of_apply, Option.elim_some, complexDerivDef_40, complexDef_294, Sum.elim_inr, d.deriv, div_eq_inv_mul]

theorem aux_lem_6984 : auxDef_9123 := by
  intro g
  refine ⟨aux_sym_408 g, ?_, fun M hM hd τ h L _ _ i y hy hζ => ((aux_lem_16984 g M hM hd).1 τ h L i y hy hζ).1.ge⟩
  unfold aux_sym_408 aux_sym_5756 auxDef_8533
  positivity

theorem aux_lem_9375 : auxDef_10397 := by
  intro g
  obtain ⟨N, hN, h⟩ := aux_lem_26651 g
  refine ⟨N, hN, fun M hM hd f => ?_⟩
  obtain ⟨q, hq, e⟩ := (h M hM hd).2.1 f
  refine ⟨q, hq, fun τ z s t hτ => ?_⟩
  rw [← complex_of_matrix_option_lem hτ]
  convert e ((τ, z), s, t) hτ using 4
  ext r
  cases r <;> rfl

end AuxNs4304
