import Proofs.ArtinGalois.FieldPrimeSpectrumFin
import Proofs.ArtinGalois.FieldIff168

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field
open Genus Genus.PolynomialRingsNs50

theorem artin_galois_iff_of_surj_lem {O κ : Type} [CommRing O] [IsLocalRing O] [Field κ] {τ : O →+* κ}
    (hτ : Function.Surjective τ) (a : O) : τ a ≠ 0 ↔ IsUnit a := by
  rw [Ne, ← RingHom.mem_ker, IsLocalRing.ker_eq_maximalIdeal τ hτ, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    not_not]

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace MatrixLinearNs112
variable (D : MatrixLinearNs112 F K g)

instance h_step_hyp_12 : IsDiscreteValuationRing D.O := artin_galois_eq_lem_9118 fun a => (D.mem a).1

instance artin_galois_mem_lem_4 : IsFractionRing D.O F := artin_galois_eq_lem_5866 fun a => (D.mem a).1

theorem val_iff_lem_2 (a : D.O) : IsUnit a ↔ D.w a = 1 := by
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
  ((algebraMap F K).comp D.O.subtype).codRestrict D.V fun a => (D.artin_galois_mem_lem_718 a).2 a.2

@[simp] theorem core_arithmetic_eq_lem_22354 (a : D.O) : (D.const a : K) = algebraMap F K a := rfl

def τ : D.O →+* D.κ := D.abelian_heights_prop_of_mvpoly_poly_lem_34.choose

theorem surj_eq_lem_54 : Function.Surjective D.τ := D.abelian_heights_prop_of_mvpoly_poly_lem_34.choose_spec.1

theorem artin_galois_eq_lem_10024 (a : D.O) : algebraMap D.κ D.L (D.τ a) = D.ρ (D.const a) :=
  (D.abelian_heights_prop_of_mvpoly_poly_lem_34.choose_spec.2 a _ rfl).symm

end MatrixLinearNs112

end Arithmetic2.MilnorWood.Field
