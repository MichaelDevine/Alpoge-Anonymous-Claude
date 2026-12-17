module
public import Proofs.Complex.ComplexMod12

public section

namespace aux_sym_5167.AuxNs6785.aux_sym_5642

namespace AuxNs252

private theorem aux_le_lem_574 {α : Type*} {s : Set α} (c : α) (h : ∀ x ∈ s, x = c) :
    (s.ncard : ℝ) ≤ 1 := by
  have hle := Set.ncard_le_ncard (show s ⊆ {c} from fun x hx => h x hx) (Set.finite_singleton c)
  rw [Set.ncard_singleton] at hle
  exact_mod_cast hle

private theorem le_of_complex_lem_39 (hS : AuxNs226) (d n : ℕ)
    (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (a : (Fin d → ℤ) → ℂ)
    (forward backward : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) × (Fin d → ℤ))
    (h_step_48858 : ∀ p q r s, R p q r s → (r, s) = forward p q)
    (h_step_45507 : ∀ p q r s, R p q r s → (p, q) = backward r s) :
    complexNormSumDef_9 d n R a ≤ complexNormSumDef_2 d n a ^ 2 := by
  have hbound := hS d n R 1 a
    (fun p _ q _ => aux_le_lem_574 (forward p q) fun aux_sym_4713 h => h_step_48858 p q aux_sym_4713.1 aux_sym_4713.2 h.2.2)
    (fun r _ s _ => aux_le_lem_574 (backward r s) fun aux_sym_9366 h => h_step_45507 aux_sym_9366.1 aux_sym_9366.2 r s h.2.2)
  simpa using hbound

end AuxNs252

open AuxNs252 in
theorem aux_lem_164 (hS : AuxNs226) (hQ : complexDef_111) : AuxNs252 := by
  intro d n a
  have h_step_44515 : complexNormSumDef_9 d n (fun x₁ x₂ x₃ x₄ => x₁ = x₃ ∧ x₂ = x₄) a ≤ complexNormSumDef_2 d n a ^ 2 :=
    le_of_complex_lem_39 hS d n _ a (fun p q => (p, q)) (fun r s => (r, s))
      (fun p q r s h => by simp [h.1, h.2]) (fun p q r s h => by simp [h.1, h.2])
  have hswap : complexNormSumDef_9 d n (fun x₁ x₂ x₃ x₄ => x₁ = x₄ ∧ x₂ = x₃) a ≤ complexNormSumDef_2 d n a ^ 2 :=
    le_of_complex_lem_39 hS d n _ a (fun p q => (q, p)) (fun r s => (s, r))
      (fun p q r s h => by simp [h.1, h.2]) (fun p q r s h => by simp [h.1, h.2])
  have hneg : complexNormSumDef_9 d n (fun x₁ x₂ x₃ x₄ => x₃ = -x₁ ∧ x₄ = -x₂) a ≤ complexNormSumDef_2 d n a ^ 2 :=
    le_of_complex_lem_39 hS d n _ a (fun p q => (-p, -q)) (fun r s => (-r, -s))
      (fun p q r s h => by simp [h.1, h.2]) (fun p q r s h => by simp [h.1, h.2])
  have h_step_25423 : complexNormSumDef_9 d n (fun x₁ x₂ x₃ x₄ => x₂ = -x₁ ∧ x₄ = -x₃) a ≤ complexNormSumDef_2 d n a ^ 2 :=
    (hQ d n (fun x₁ x₂ x₃ x₄ => x₃ = -x₁ ∧ x₄ = -x₂) (fun _ _ _ _ => False) a).2.2.trans_le hneg
  have hcover := (hQ d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄))
    (fun x₁ x₂ x₃ x₄ => (x₁ = x₃ ∧ x₂ = x₄) ∨ (x₁ = x₄ ∧ x₂ = x₃) ∨ (x₂ = -x₁ ∧ x₄ = -x₃)) a).1
    (by
      rintro x₁ x₂ x₃ x₄ ⟨hsum, h | h | h⟩
      · exact Or.inr (Or.inr ⟨by linear_combination h, by linear_combination h - hsum⟩)
      · exact Or.inl ⟨h, by linear_combination hsum - h⟩
      · exact Or.inr (Or.inl ⟨h, by linear_combination hsum - h⟩))
  have h_step_35130 := (hQ d n (fun x₁ x₂ x₃ x₄ => x₁ = x₃ ∧ x₂ = x₄)
    (fun x₁ x₂ x₃ x₄ => (x₁ = x₄ ∧ x₂ = x₃) ∨ (x₂ = -x₁ ∧ x₄ = -x₃)) a).2.1
  have h_step_29447 := (hQ d n (fun x₁ x₂ x₃ x₄ => x₁ = x₄ ∧ x₂ = x₃)
    (fun x₁ x₂ x₃ x₄ => x₂ = -x₁ ∧ x₄ = -x₃) a).2.1
  linarith

end aux_sym_5167.AuxNs6785.aux_sym_5642
