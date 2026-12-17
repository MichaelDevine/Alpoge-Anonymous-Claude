import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56
import Proofs.NumberField.NumberFieldPlaceDerivationEq3

noncomputable section

namespace aux_sym_5167.AuxNs436
namespace AuxNs509

open MvPolynomial Matrix aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57

theorem eq_of_mvpoly_ring_hom_lem_4 {σ F : Type} [Fintype σ] [Field F] [CharZero F] (φ : F →+* F)
    (P : MvPolynomial (σ ⊕ Unit) ℤ) (c r : σ → ℚ) {t t' w w' : F} (ht : φ t = t')
    (h : ∑ j, aeval (Sum.elim (fun j => (c j : F)) fun _ => t) (pderiv (.inl j) P) * r j +
      aeval (Sum.elim (fun j => (c j : F)) fun _ => t) (pderiv (.inr ()) P) * w = 0)
    (h' : ∑ j, aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inl j) P) * r j +
      aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inr ()) P) * w' = 0)
    (aux_sym_8036 : aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inr ()) P) ≠ 0) : φ w = w' := by
  have hφ : ∀ Q : MvPolynomial (σ ⊕ Unit) ℤ, φ (aeval (Sum.elim (fun j => (c j : F)) fun _ => t) Q) =
      aeval (Sum.elim (fun j => (c j : F)) fun _ => t') Q := fun Q => by
    rw [MvpolyRingHomNs.aeval_of_mvpoly_lem_11]
    refine congrArg (fun s => aeval s Q) (funext fun i => ?_)
    rcases i with j | u
    · simp
    · simp [ht]
  have h2 := congrArg φ h
  simp only [map_add, map_sum, map_mul, hφ, map_ratCast, map_zero] at h2
  have hd : aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inr ()) P) * (φ w - w') = 0 := by
    linear_combination h2 - h'
  exact sub_eq_zero.1 ((mul_eq_zero.1 hd).resolve_left aux_sym_8036)


end AuxNs509
end aux_sym_5167.AuxNs436
