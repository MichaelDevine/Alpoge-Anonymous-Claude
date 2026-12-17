import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq33
import Proofs.IntermediateField.IntermediateFieldNumberFieldLaurentIff2

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field
open AuxNs3968 AuxNs3968.AuxNs204

theorem iff_of_local_ring_ring_hom_lem {O κ : Type} [CommRing O] [IsLocalRing O] [Field κ] {τ : O →+* κ}
    (hτ : Function.Surjective τ) (a : O) : τ a ≠ 0 ↔ IsUnit a := by
  rw [Ne, ← RingHom.mem_ker, IsLocalRing.ker_eq_maximalIdeal τ hτ, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    not_not]

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace AuxNs353
variable (D : AuxNs353 F K g)

instance h_step_12 : IsDiscreteValuationRing D.O := aux_lem_28791 fun a => (D.mem a).1

instance aux_lem_125 : IsFractionRing D.O F := aux_lem_18808 fun a => (D.mem a).1

theorem aux_iff_lem_14 (a : D.O) : IsUnit a ↔ D.w a = 1 := by
  have ha := (D.mem a).1.1 a.2
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    have h1 : D.w a * D.w b = 1 := by rw [← map_mul, ← Subring.coe_mul, hb, Subring.coe_one, map_one]
    have hb1 := (D.mem b).1.1 b.2
    nlinarith [apply_nonneg D.w (a : F), apply_nonneg D.w (b : F)]
  · intro h
    have h0 : (a : F) ≠ 0 := fun h0 => by simp [h0] at h
    exact IsUnit.of_mul_eq_one ⟨(a : F)⁻¹, (D.mem _).1.2 (by rw [map_inv₀, h, inv_one])⟩
      (Subtype.ext (mul_inv_cancel₀ h0))

def const : D.O →+* D.V :=
  ((algebraMap F K).comp D.O.subtype).codRestrict D.V fun a => (D.aux_sym_5914 a).2 a.2

@[simp] theorem aux_eq_lem_14414 (a : D.O) : (D.const a : K) = algebraMap F K a := rfl

def τ : D.O →+* D.κ := D.aux_lem_9818.choose

theorem aux_surjective_lem_57 : Function.Surjective D.τ := D.aux_lem_9818.choose_spec.1

theorem alg_hom_eq_lem_396 (a : D.O) : algebraMap D.κ D.L (D.τ a) = D.ρ (D.const a) :=
  (D.aux_lem_9818.choose_spec.2 a _ rfl).symm

end AuxNs353

end aux_sym_5167.aux_sym_7962.Field
