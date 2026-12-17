import Proofs.General.AuxLemmas411
import Proofs.General.AuxLeLemmas21

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6557
open aux_sym_5167.aux_sym_10058.aux_sym_5681

namespace AuxNs4707

theorem aux_le_lem_1246 (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g : ℕ) (C : ℝ)
    (hcard : Fintype.card ζ + Fintype.card φ + A ≤ g) (hC : C ≤ g) :
    cardDef_87 ζ φ A C ≤ 100 * (g + 2) ^ 4 := by
  unfold cardDef_87
  rw [Nat.ceil_le]
  have hs : ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ≤ (g : ℝ) + 2 := by
    have : Fintype.card ζ + Fintype.card φ + 2 ≤ g + 2 := by omega
    exact_mod_cast this
  have hA : (A : ℝ) + 2 ≤ (g : ℝ) + 2 := by
    have : A ≤ g := by omega
    exact_mod_cast Nat.add_le_add_right this 2
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hm : max C 0 + 1 ≤ (g : ℝ) + 2 := by
    have : max C 0 ≤ g := max_le hC hg
    linarith
  have hs₀ : (0 : ℝ) ≤ ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm₀ : (0 : ℝ) ≤ max C 0 + 1 := by have := le_max_right C 0; linarith
  calc 100 * ((A : ℝ) + 2) * ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ^ 2 * (max C 0 + 1)
      ≤ 100 * ((g : ℝ) + 2) * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) := by gcongr
    _ = ((100 * (g + 2) ^ 4 : ℕ) : ℝ) := by push_cast; ring

theorem aux_le_lem_8175 {G : ℕ → ℕ} (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (g : ℕ) : 100 * (g + 2) ^ 4 ≤ G^[4] g := by
  have h₂ : 1000 ≤ G^[2] g := hG.aux_le_lem_4309 g
  have hb : g + 2 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.aux_le_lem_2123 g) (by norm_num)
  have hp : (g + 2) ^ 4 ≤ G^[3] g := hG.aux_sym_32 hb (by omega)
  have hc : 100 ≤ G^[3] g := hG.up (i := 2) (by omega) (by norm_num)
  exact hG.aux_sym_351 hc hp

end AuxNs4707

open AuxNs4707 in
theorem aux_sym_6795 : AuxNs4707 := by
  intro h den dom aux_sym_1126 G G' hL ζ φ _ _ A g C hcard hC
  refine ⟨cardDef_87 ζ φ A C, ?_, h den dom aux_sym_1126 ζ φ A C⟩
  exact hL.le ((aux_le_lem_1246 ζ φ A g C hcard hC).trans (aux_le_lem_8175 hL.1 g)) (by norm_num)

end aux_sym_5167.AuxNs105.AuxNs6557
