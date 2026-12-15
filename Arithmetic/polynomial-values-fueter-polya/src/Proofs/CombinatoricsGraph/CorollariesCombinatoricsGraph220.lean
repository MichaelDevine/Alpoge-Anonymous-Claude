module
public import Proofs.AbelianHeights.CorollariesAbelianHeights154

@[expose] public section

namespace Corollaries

open UpperHalfPlane ModularGroup
open scoped MatrixGroups

def combinatoricsGraphDef_220 (c : ℕ) : Finset SL(2, ℤ) :=
  if c = 0 then {1, -1, S * T, -(S * T), T⁻¹ * S, -(T⁻¹ * S)} else {1, -1, S, -S}

theorem combinatorics_graph_iff_lem_172 : abelianHeightsDef_154 0 = UpperHalfPlane.ρ := by
  apply UpperHalfPlane.ext
  simp [abelianHeightsDef_154, UpperHalfPlane.ρ, Complex.ext_iff]

theorem combinatorics_graph_iff_lem_502 (c : ℕ) (U : SL(2, ℤ)) :
    U • abelianHeightsDef_154 c = abelianHeightsDef_154 c ↔ U ∈ combinatoricsGraphDef_220 c := by
  by_cases hc : c = 0
  · subst hc
    rw [combinatorics_graph_iff_lem_172]
    simp only [combinatoricsGraphDef_220, ↓reduceIte]
    exact ModularGroup.stabilizer_ρ
  · have h : abelianHeightsDef_154 c = UpperHalfPlane.I := by simp [abelianHeightsDef_154, hc]
    rw [h]
    simp only [combinatoricsGraphDef_220, hc, ↓reduceIte]
    exact ModularGroup.stabilizer_I

theorem card_le_lem_674 (c : ℕ) : (combinatoricsGraphDef_220 c).card ≤ 6 := by
  unfold combinatoricsGraphDef_220
  split_ifs
  · exact Finset.card_le_six
  · exact Finset.card_le_four.trans (by norm_num)

theorem combinatorics_graph_lt_lem_298 (c : ℕ) : 1 ∈ combinatoricsGraphDef_220 c := by
  unfold combinatoricsGraphDef_220
  split_ifs <;> simp

end Corollaries
