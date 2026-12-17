module
public import Proofs.NumberField.NumberFieldValuationMatrix4

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane ModularGroup
open scoped MatrixGroups

def finsetDef_139 (c : ℕ) : Finset SL(2, ℤ) :=
  if c = 0 then {1, -1, S * T, -(S * T), T⁻¹ * S, -(T⁻¹ * S)} else {1, -1, S, -S}

theorem aux_eq_lem_6244 : complexDef_102 0 = UpperHalfPlane.ρ := by
  apply UpperHalfPlane.ext
  simp [complexDef_102, UpperHalfPlane.ρ, Complex.ext_iff]

theorem aux_iff_lem_2063 (c : ℕ) (U : SL(2, ℤ)) :
    U • complexDef_102 c = complexDef_102 c ↔ U ∈ finsetDef_139 c := by
  by_cases hc : c = 0
  · subst hc
    rw [aux_eq_lem_6244]
    simp only [finsetDef_139, ↓reduceIte]
    exact ModularGroup.stabilizer_ρ
  · have h : complexDef_102 c = UpperHalfPlane.I := by simp [complexDef_102, hc]
    rw [h]
    simp only [finsetDef_139, hc, ↓reduceIte]
    exact ModularGroup.stabilizer_I

theorem card_le_lem_240 (c : ℕ) : (finsetDef_139 c).card ≤ 6 := by
  unfold finsetDef_139
  split_ifs
  · exact Finset.card_le_six
  · exact Finset.card_le_four.trans (by norm_num)

theorem aux_mem_lem_1014 (c : ℕ) : 1 ∈ finsetDef_139 c := by
  unfold finsetDef_139
  split_ifs <;> simp

end AuxNs3019
