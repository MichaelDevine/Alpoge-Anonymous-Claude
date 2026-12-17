module
public import Proofs.NumberField.NumberFieldKaehlerFinrank

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs6232

open NumberField

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def subalgebraSubmonoidDef (B O : Subalgebra (𝓞 L) K) : Submonoid B where
  carrier := {s | (s : K) ≠ 0 ∧ (s : K)⁻¹ ∈ O}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simpa using mul_ne_zero ha hb, ?_⟩
    simpa [mul_inv] using O.mul_mem hb' ha'
  one_mem' := ⟨by simp, by simpa using O.one_mem⟩

public theorem aux_lem_8336 : numberFieldSubalgebraDef_2 := by
  intro L K _ _ _ _ B O hB h_step_48952 hfr
  obtain ⟨-, -, hft, aux_sym_4595⟩ := hB
  letI : Algebra B O := (Subalgebra.inclusion h_step_48952).toRingHom.toAlgebra
  haveI : IsScalarTower (𝓞 L) B O := IsScalarTower.of_algebraMap_eq fun r => rfl
  haveI : IsLocalization (subalgebraSubmonoidDef B O) O := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs0, h_step_16278⟩
      exact isUnit_iff_exists_inv.mpr ⟨⟨_, h_step_16278⟩, Subtype.ext (show (s : K) * (s : K)⁻¹ = 1 from
        mul_inv_cancel₀ hs0)⟩
    · rintro ⟨z, hz⟩
      obtain ⟨b, hb, s, hs, hs0, h_step_16278, rfl⟩ := hfr z hz
      exact ⟨(⟨b, hb⟩, ⟨⟨s, hs⟩, hs0, h_step_16278⟩), Subtype.ext (show b * s⁻¹ * s = b by
        rw [mul_assoc, inv_mul_cancel₀ hs0, mul_one])⟩
    · intro x y h
      exact ⟨1, by rw [Subalgebra.inclusion_injective h_step_48952 h]⟩
  have h1 : Algebra.EssFiniteType B O := Algebra.EssFiniteType.of_isLocalization (S := O) (subalgebraSubmonoidDef B O)
  have h2 : Algebra.FormallySmooth B O := Algebra.FormallySmooth.of_isLocalization (Rₘ := O) (subalgebraSubmonoidDef B O)
  exact ⟨Algebra.EssFiniteType.comp (R := 𝓞 L) (S := B) (T := O),
    Algebra.FormallySmooth.comp (R := 𝓞 L) (A := B) (B := O)⟩

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs6232
