import Proofs.CoreArithmetic.CoreArithmeticNs3806CoreArithmeticNs942
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

noncomputable section
namespace Arithmetic2.Variants.CoreArithmeticNs3806
open Arithmetic2.AllDegreesForm.WittSubspaceNs612

namespace CoreArithmeticNs942

private theorem core_arithmetic_le_lem_4818 {G G' : ℕ → ℕ} (hL : Arithmetic2.V.EffectiveForm.Lift G G') (n : ℕ) : 20 * (n + 1) ≤ G' n := by
  have hG := hL.1
  have h₁ : n + 1 ≤ G^[2] n := hG.up (hG.artin_galois_le_lem_3310 1 n) (by norm_num)
  have h₂ : 20 ≤ G^[2] n := le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 n)
  exact hL.le (hG.tensor_liouville_le_lem_8 h₂ h₁) (by norm_num)

end CoreArithmeticNs942

theorem card_eq_lem_378 : CoreArithmeticNs942 := by
  intro h hd hr G G' hL μ _ _
  refine ⟨20 * ((Fintype.card μ : ℝ) + 1), ?_, h hd hr μ⟩
  exact_mod_cast CoreArithmeticNs942.core_arithmetic_le_lem_4818 hL (Fintype.card μ)

end Arithmetic2.Variants.CoreArithmeticNs3806
