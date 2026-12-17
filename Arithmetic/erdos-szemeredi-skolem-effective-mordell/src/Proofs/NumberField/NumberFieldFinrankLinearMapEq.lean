module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation11
public import Mathlib.FieldTheory.PrimitiveElement

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886
open NumberField Module

namespace AuxNs4712

variable {K L : Type} [Field K] [Field L]

public theorem aux_lem_6477 [Algebra K L] [NumberField K] [NumberField L] {L₁ : Type} [Field L₁]
    [NumberField L₁] (a : K →+* L₁) : ∃ (L₂ : Type) (_ : Field L₂) (_ : NumberField L₂) (i : L →+* L₂)
      (i₁ : L₁ →+* L₂), i.comp (algebraMap K L) = i₁.comp a := by
  letI : Algebra K (AlgebraicClosure L₁) := ((algebraMap L₁ (AlgebraicClosure L₁)).comp a).toAlgebra
  let σ : L →ₐ[K] AlgebraicClosure L₁ := IsAlgClosed.lift
  let h_step_28629 := σ.toRingHom.toRatAlgHom
  let h_step_10224 := (algebraMap L₁ (AlgebraicClosure L₁)).toRatAlgHom
  haveI : FiniteDimensional ℚ h_step_28629.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField h_step_28629).toLinearEquiv
  haveI : FiniteDimensional ℚ h_step_10224.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField h_step_10224).toLinearEquiv
  let F := h_step_28629.fieldRange ⊔ h_step_10224.fieldRange
  haveI : NumberField F := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ F).injective }
  refine ⟨F, inferInstance, inferInstance,
    σ.toRingHom.codRestrict F.toSubfield fun x => (le_sup_left : h_step_28629.fieldRange ≤ F) ⟨x, rfl⟩,
    (algebraMap L₁ (AlgebraicClosure L₁)).codRestrict F.toSubfield
      fun x => (le_sup_right : h_step_10224.fieldRange ≤ F) ⟨x, rfl⟩, ?_⟩
  ext x
  exact σ.commutes x

theorem finrank_ring_hom_eq_of_number_field_lem [Algebra K L] [NumberField K] [NumberField L] [FiniteDimensional K L]
    (t : K →+* ℂ) :
    Nat.card {s : L →+* ℂ // s.comp (algebraMap K L) = t} = finrank K L := by
  letI : Algebra K ℂ := t.toAlgebra
  rw [← AlgHom.card K L ℂ, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun s => { s.1 with commutes' := fun x => congrArg (· x) s.2 }
      invFun := fun σ => ⟨σ.toRingHom, RingHom.ext σ.commutes⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

public theorem finrank_ring_hom_eq_of_number_field_lem_5 [Algebra K L] [NumberField K] [NumberField L] [IsScalarTower ℚ K L]
    [FiniteDimensional K L] (F : (K →+* ℂ) → ℝ) :
    (∑ s : L →+* ℂ, F (s.comp (algebraMap K L))) / finrank ℚ L = (∑ t, F t) / finrank ℚ K := by
  classical
  have hsum : ∑ s : L →+* ℂ, F (s.comp (algebraMap K L)) = finrank K L * ∑ t, F t := by
    rw [← Finset.sum_fiberwise Finset.univ (fun s : L →+* ℂ => s.comp (algebraMap K L)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => F t) fun s hs => by rw [(Finset.mem_filter.1 hs).2],
      Finset.sum_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, finrank_ring_hom_eq_of_number_field_lem,
      nsmul_eq_mul]
  have aux_sym_8036 : (finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [hsum, ← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul, mul_comm (finrank ℚ K : ℝ),
    mul_div_mul_left _ _ aux_sym_8036]

end AuxNs4712

end aux_sym_5167.aux_sym_6953.AuxNs4886
