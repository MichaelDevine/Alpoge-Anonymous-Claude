import Proofs.CoreArithmetic.CoreArithmeticNs3806CoreArithmeticNs942
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

noncomputable section
namespace Arithmetic2.Variants.CoreArithmeticNs3806
open Arithmetic2.AllDegreesForm.WittSubspaceNs612

namespace CoreArithmeticNs2754

theorem core_arithmetic_le_of_card_lem_2 (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g : ℕ) (C : ℝ)
    (hcard : Fintype.card ζ + Fintype.card φ + A ≤ g) (hC : C ≤ g) :
    cardDef_66 ζ φ A C ≤ 100 * (g + 2) ^ 4 := by
  unfold cardDef_66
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

theorem core_arithmetic_le_lem_5262 {G : ℕ → ℕ} (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) (g : ℕ) : 100 * (g + 2) ^ 4 ≤ G^[4] g := by
  have h₂ : 1000 ≤ G^[2] g := hG.core_arithmetic_le_lem_2840 g
  have hb : g + 2 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.witt_subspace_le_lem_236 g) (by norm_num)
  have hp : (g + 2) ^ 4 ≤ G^[3] g := hG.artin_galois_le_of_nat_deg_lem hb (by omega)
  have hc : 100 ≤ G^[3] g := hG.up (i := 2) (by omega) (by norm_num)
  exact hG.tensor_liouville_le_lem_8 hc hp

end CoreArithmeticNs2754

open CoreArithmeticNs2754 in
theorem core_arithmetic_eq_lem_15676 : CoreArithmeticNs2754 := by
  intro h den dom polynomialRingsDef_124 G G' hL ζ φ _ _ A g C hcard hC
  refine ⟨cardDef_66 ζ φ A C, ?_, h den dom polynomialRingsDef_124 ζ φ A C⟩
  exact hL.le ((core_arithmetic_le_of_card_lem_2 ζ φ A g C hcard hC).trans (core_arithmetic_le_lem_5262 hL.1 g)) (by norm_num)

end Arithmetic2.Variants.CoreArithmeticNs3806
