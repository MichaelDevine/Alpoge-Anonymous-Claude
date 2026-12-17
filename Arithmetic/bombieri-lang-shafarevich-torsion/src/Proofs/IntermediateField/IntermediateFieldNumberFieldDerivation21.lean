module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open aux_sym_5167.aux_sym_6953.AuxNs108 aux_sym_5167.aux_sym_6953.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs365

variable [Algebra aux_sym_7787 ℂ]

omit [Algebra aux_sym_7787 ℂ] in
theorem of_number_field_lem_80 (K : aux_decl_563) [NumberField K] : Countable K :=
  Finsupp.Countable.of_moduleFinite (R := ℚ)

omit [Algebra aux_sym_7787 ℂ] in
theorem subfield_of_complex_lem {S : Set ℂ} (hS : S.Countable) : Countable (Subfield.closure S) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Subfield.cardinalMk_closure_le_max S).trans (max_le ?_ le_rfl)
  exact Cardinal.mk_le_aleph0_iff.2 hS.to_subtype

theorem alg_hom_lem_176 {J : Type} {t : J → ℂ} (ht : AlgebraicIndependent aux_sym_7787 t)
    (a : J → aux_sym_7787) {b : aux_sym_7787} (hb : b ≠ 0) :
    AlgebraicIndependent aux_sym_7787 fun j => algebraMap aux_sym_7787 ℂ (a j) + algebraMap aux_sym_7787 ℂ b * t j := by
  set f : J → MvPolynomial J aux_sym_7787 := fun j =>
    MvPolynomial.C (a j) + MvPolynomial.C b * MvPolynomial.X j
  set g : J → MvPolynomial J aux_sym_7787 := fun j =>
    MvPolynomial.C (-(a j / b)) + MvPolynomial.C b⁻¹ * MvPolynomial.X j
  have hgf : ∀ p, MvPolynomial.bind₁ g (MvPolynomial.bind₁ f p) = p := by
    intro p
    have hX : (fun j => MvPolynomial.bind₁ g (f j)) = MvPolynomial.X := by
      funext j
      simp only [f, g, map_add, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
      rw [mul_add, ← add_assoc, ← MvPolynomial.C_mul, ← map_add, ← mul_assoc, ← MvPolynomial.C_mul,
        mul_inv_cancel₀ hb, map_one, one_mul]
      field_simp
      simp
    rw [MvPolynomial.bind₁_bind₁, hX, MvPolynomial.bind₁_X_left, AlgHom.id_apply]
  rw [algebraicIndependent_iff]
  intro p hp
  have h0 : MvPolynomial.aeval t (MvPolynomial.bind₁ f p) = 0 := by
    rw [MvPolynomial.aeval_bind₁]
    convert hp using 2
    ext j
    simp [f]
  rw [← hgf p, ht.eq_zero_of_aeval_eq_zero _ h0, map_zero]

theorem aux_lem_21649 (hD : AuxNs4363) {J : Type} {T : J → ℂ}
    (hT : AlgebraicIndependent aux_sym_7787 T) (c : J → ℂ) :
    ∃ D : Derivation aux_sym_7787 ℂ ℂ, ∀ j, D (T j) = c j := by
  obtain ⟨D, -, h_step_3241⟩ := (hD J T).1 ⊥ c (hT.extendScalars _)
  exact ⟨D, h_step_3241⟩

end aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs365
