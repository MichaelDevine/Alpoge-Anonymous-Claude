import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module aux_sym_4033.AuxNs954 aux_sym_7646.BirationalCaseInternal aux_sym_7646.FieldCaseInternal aux_sym_7646.GeneralTypeCaseInternal

namespace aux_sym_7646.GeneralCaseInternal

def AuxNs1889 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (κ : ℕ), κ = (2 * finrank ℚ K) ^ G (N + d) →
  (∀ I : Ideal (MvPolynomial (Fin N) K), IsGeneralInternal n d I → GoodOutsideInternal n S I → ∃ (L R : Type) (_ : Field L)
    (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R) (t : Fin (n + 1) → R)
    (χ : MvPolynomial (Fin (n + 1)) K), finrank ℚ L ≤ κ ∧ auxDef_3164 (I.map (map (algebraMap K L))) x ∧
      IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap K L) χ) = 0 ∧ χ.totalDegree ≤ κ ∧
        ∀ α, Height.logHeight₁ (χ.coeff α) ≤ κ * aux_decl_449 S) ∧
  (∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * aux_decl_449 S) ∧
    ∀ I, IsGeneralInternal n d I → GoodOutsideInternal n S I → ∃ J ∈ T, AuxNs164 K I J) ∧
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * aux_decl_449 S) ∧
    ∀ I, auxDef_12003 n d I → GoodOutsideInternal n S I → ∃ J ∈ T, AuxNs6453 I J

end aux_sym_7646.GeneralCaseInternal
