import Proofs.CoreArithmetic.CoreArithmeticNs3806CoreArithmeticNs942
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

noncomputable section
namespace Arithmetic2.Variants.CoreArithmeticNs3806
open Arithmetic2.AllDegreesForm.WittSubspaceNs612

namespace CoreArithmeticNs790

theorem core_arithmetic_le_lem_5162 {G : ℕ → ℕ} (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) (g : ℕ) : 16 * (g + 4) ^ 4 ≤ G^[6] g := by
  have hb : g + 4 ≤ G^[4] g := hG.artin_galois_le_lem_3310 4 g
  have hp : (g + 4) ^ 4 ≤ G^[5] g := hG.artin_galois_le_of_nat_deg_lem hb (by omega)
  have hc : 16 ≤ G^[5] g := hG.up (i := 2) ((by norm_num : 16 ≤ 1000).trans (hG.core_arithmetic_le_lem_2840 g)) (by norm_num)
  exact hG.tensor_liouville_le_lem_8 hc hp

theorem abelian_heights_le_lem_322 (N k a a' κ E g : ℕ) (h : N + k + a + a' + κ + E ≤ g) :
    (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (E + 1) * (N + 1) * (κ + 1) * (a' + 1) ≤ (g + 4) * (g + 4) * (g + 4) * (g + 4) := by
    gcongr <;> omega
  have h2 : g + 4 ≤ (g + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h3 : (g + 4) * (g + 4) * (g + 4) * (g + 4) = (g + 4) ^ 4 := by ring
  omega

theorem core_arithmetic_le_lem_66 (N k a a' κ E Γ g : ℕ) (h : N + k + a + a' + κ + E + Γ ≤ g) :
    16 * (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ (g + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (g + 4) ^ 3 ≤ (g + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

end CoreArithmeticNs790

open CoreArithmeticNs790 in
theorem core_arithmetic_eq_lem_14686 : CoreArithmeticNs790 := by
  intro h core_arithmetic_eq_lem_14920 G G' hL N n k a a' κ E hn
  refine ⟨(E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k,
    hL.le ((abelian_heights_le_lem_322 N k a a' κ E _ (by omega)).trans (core_arithmetic_le_lem_5162 hL.1 _)) (by norm_num),
    fun Γ k' hk' => h core_arithmetic_eq_lem_14920 N n k a a' κ E hn Γ k' ?_⟩
  exact (core_arithmetic_le_lem_66 N k a a' κ E Γ _ (by omega)).trans
    ((hL.le (core_arithmetic_le_lem_5162 hL.1 _) (by norm_num)).trans hk')

end Arithmetic2.Variants.CoreArithmeticNs3806
