module
public import Proofs.Computability.PrimeLogComputable2
public import Proofs.General.AuxLemmas1171

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019 aux_sym_5167.AuxNs3164

theorem aux_lem_20758 {K : ℕ → ℕ} (hK : auxDef_4824 K)
    (h_step_30690 : auxDef_6201) (h_step_309 : AuxNs5784) (aux_sym_6448 : AuxNs696)
    (h_step_43202 : AuxNs2011)
    (h_step_46825 : ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → primeDef_162 p n →
      ¬ p ^ 2 ∣ Nat.fib (auxDef_6870 p))
    (h₁ : AuxNs5484) (h₂ : AuxNs5347)
    (h₃ : AuxNs3191) :
    primeLogDef_3 10 (auxDef_4102 (K 63)) := by
  have hε : (1 : ℝ) / (((63 : ℕ) : ℝ) + 1) = 1 / 64 := by norm_num
  have hB := aux_lem_33132 (by positivity) (hK 63)
  rw [hε] at hB
  exact h₃ _ (h₂ _ (h₁ h_step_30690 _ hB) h_step_309 aux_sym_6448 h_step_43202) h_step_46825 h_step_43202

end aux_sym_5167.AuxNs3164.AuxNs3439
