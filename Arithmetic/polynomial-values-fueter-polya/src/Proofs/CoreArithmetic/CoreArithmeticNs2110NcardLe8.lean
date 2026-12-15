module
public import Proofs.CoreArithmetic.CoreArithmeticNs2110NcardAbsNe

public section

namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

namespace CoreArithmeticNs126

private theorem ncard_le_lem_8 {α : Type*} {s : Set α} (c : α) (h : ∀ x ∈ s, x = c) :
    (s.ncard : ℝ) ≤ 1 := by
  have hle := Set.ncard_le_ncard (show s ⊆ {c} from fun x hx => h x hx) (Set.finite_singleton c)
  rw [Set.ncard_singleton] at hle
  exact_mod_cast hle

private theorem core_arithmetic_le_lem_2112 (hS : CoreArithmeticNs110) (d n : ℕ)
    (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (a : (Fin d → ℤ) → ℂ)
    (forward backward : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) × (Fin d → ℤ))
    (h_step_hyp_55184 : ∀ p q r s, R p q r s → (r, s) = forward p q)
    (h_step_hyp_51382 : ∀ p q r s, R p q r s → (p, q) = backward r s) :
    coreArithmeticDef_2580 d n R a ≤ normSumDef_2 d n a ^ 2 := by
  have hbound := hS d n R 1 a
    (fun p _ q _ => ncard_le_lem_8 (forward p q) fun matrixLinearDef_666 h => h_step_hyp_55184 p q matrixLinearDef_666.1 matrixLinearDef_666.2 h.2.2)
    (fun r _ s _ => ncard_le_lem_8 (backward r s) fun polynomialRingsDef_1072 h => h_step_hyp_51382 polynomialRingsDef_1072.1 polynomialRingsDef_1072.2 r s h.2.2)
  simpa using hbound

end CoreArithmeticNs126

open CoreArithmeticNs126 in
theorem core_arithmetic_le_lem_38 (hS : CoreArithmeticNs110) (hQ : IsCoreArithmeticLePred70) : CoreArithmeticNs126 := by
  intro d n a
  have h_step_hyp_50286 : coreArithmeticDef_2580 d n (fun x₁ x₂ x₃ x₄ => x₁ = x₃ ∧ x₂ = x₄) a ≤ normSumDef_2 d n a ^ 2 :=
    core_arithmetic_le_lem_2112 hS d n _ a (fun p q => (p, q)) (fun r s => (r, s))
      (fun p q r s h => by simp [h.1, h.2]) (fun p q r s h => by simp [h.1, h.2])
  have hswap : coreArithmeticDef_2580 d n (fun x₁ x₂ x₃ x₄ => x₁ = x₄ ∧ x₂ = x₃) a ≤ normSumDef_2 d n a ^ 2 :=
    core_arithmetic_le_lem_2112 hS d n _ a (fun p q => (q, p)) (fun r s => (s, r))
      (fun p q r s h => by simp [h.1, h.2]) (fun p q r s h => by simp [h.1, h.2])
  have hneg : coreArithmeticDef_2580 d n (fun x₁ x₂ x₃ x₄ => x₃ = -x₁ ∧ x₄ = -x₂) a ≤ normSumDef_2 d n a ^ 2 :=
    core_arithmetic_le_lem_2112 hS d n _ a (fun p q => (-p, -q)) (fun r s => (-r, -s))
      (fun p q r s h => by simp [h.1, h.2]) (fun p q r s h => by simp [h.1, h.2])
  have h_step_hyp_28776 : coreArithmeticDef_2580 d n (fun x₁ x₂ x₃ x₄ => x₂ = -x₁ ∧ x₄ = -x₃) a ≤ normSumDef_2 d n a ^ 2 :=
    (hQ d n (fun x₁ x₂ x₃ x₄ => x₃ = -x₁ ∧ x₄ = -x₂) (fun _ _ _ _ => False) a).2.2.trans_le hneg
  have hcover := (hQ d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄))
    (fun x₁ x₂ x₃ x₄ => (x₁ = x₃ ∧ x₂ = x₄) ∨ (x₁ = x₄ ∧ x₂ = x₃) ∨ (x₂ = -x₁ ∧ x₄ = -x₃)) a).1
    (by
      rintro x₁ x₂ x₃ x₄ ⟨hsum, h | h | h⟩
      · exact Or.inr (Or.inr ⟨by linear_combination h, by linear_combination h - hsum⟩)
      · exact Or.inl ⟨h, by linear_combination hsum - h⟩
      · exact Or.inr (Or.inl ⟨h, by linear_combination hsum - h⟩))
  have h_eq_hyp_6100 := (hQ d n (fun x₁ x₂ x₃ x₄ => x₁ = x₃ ∧ x₂ = x₄)
    (fun x₁ x₂ x₃ x₄ => (x₁ = x₄ ∧ x₂ = x₃) ∨ (x₂ = -x₁ ∧ x₄ = -x₃)) a).2.1
  have h_mem_hyp_2252 := (hQ d n (fun x₁ x₂ x₃ x₄ => x₁ = x₄ ∧ x₂ = x₃)
    (fun x₁ x₂ x₃ x₄ => x₂ = -x₁ ∧ x₄ = -x₃) a).2.1
  linarith

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110
