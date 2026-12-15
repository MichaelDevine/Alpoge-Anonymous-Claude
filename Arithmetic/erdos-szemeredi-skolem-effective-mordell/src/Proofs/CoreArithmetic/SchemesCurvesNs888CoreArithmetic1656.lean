module
public import Proofs.SchemesCurves.SchemesCurvesNs888SchemesCurvesExists

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs888

open NumberField

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def coreArithmeticDef_1656 (B O : Subalgebra (𝓞 L) K) : Submonoid B where
  carrier := {s | (s : K) ≠ 0 ∧ (s : K)⁻¹ ∈ O}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simpa using mul_ne_zero ha hb, ?_⟩
    simpa [mul_inv] using O.mul_mem hb' ha'
  one_mem' := ⟨by simp, by simpa using O.one_mem⟩

public theorem core_arithmetic_eq_lem_6436 : SchemesCurvesStruct220 := by
  intro L K _ _ _ _ B O hB h_eq_hyp_8564 hfr
  obtain ⟨-, -, hft, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := hB
  letI : Algebra B O := (Subalgebra.inclusion h_eq_hyp_8564).toRingHom.toAlgebra
  haveI : IsScalarTower (𝓞 L) B O := IsScalarTower.of_algebraMap_eq fun r => rfl
  haveI : IsLocalization (coreArithmeticDef_1656 B O) O := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs0, h_eq_hyp_2826⟩
      exact isUnit_iff_exists_inv.mpr ⟨⟨_, h_eq_hyp_2826⟩, Subtype.ext (show (s : K) * (s : K)⁻¹ = 1 from
        mul_inv_cancel₀ hs0)⟩
    · rintro ⟨z, hz⟩
      obtain ⟨b, hb, s, hs, hs0, h_eq_hyp_2826, rfl⟩ := hfr z hz
      exact ⟨(⟨b, hb⟩, ⟨⟨s, hs⟩, hs0, h_eq_hyp_2826⟩), Subtype.ext (show b * s⁻¹ * s = b by
        rw [mul_assoc, inv_mul_cancel₀ hs0, mul_one])⟩
    · intro x y h
      exact ⟨1, by rw [Subalgebra.inclusion_injective h_eq_hyp_8564 h]⟩
  have h1 : Algebra.EssFiniteType B O := Algebra.EssFiniteType.of_isLocalization (S := O) (coreArithmeticDef_1656 B O)
  have h2 : Algebra.FormallySmooth B O := Algebra.FormallySmooth.of_isLocalization (Rₘ := O) (coreArithmeticDef_1656 B O)
  exact ⟨Algebra.EssFiniteType.comp (R := 𝓞 L) (S := B) (T := O),
    Algebra.FormallySmooth.comp (R := 𝓞 L) (A := B) (B := O)⟩

end Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs888
