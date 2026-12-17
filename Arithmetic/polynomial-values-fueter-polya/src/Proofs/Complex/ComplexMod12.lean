module
public import Proofs.Norm.ComplexNormFinset6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.aux_sym_5642

def auxDef_4977 (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ (B : ℕ) (e z : Fin 4 → ℤ), 1 ≤ B → aux_sym_552 e = 1 →
  aux_sym_3072 e ≤ B → aux_sym_3072 z ≤ B →
    ({y : Fin 4 → ℤ | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
      aux_sym_3072 (aux_sym_497 y) ≤ aux_sym_3072 e ∧ aux_sym_3072 (aux_sym_497 (z - y)) ≤ aux_sym_3072 e}.ncard : ℝ) ≤
      C ε * (B : ℝ) ^ ε

def complexDef_512 (K : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  aux_sym_1195 4 n a ≤ K ε * (n : ℝ) ^ ε * complexNormSumDef_2 4 n a ^ 2

def auxDef_28 : Prop := ∀ (d : ℕ) (m : ℤ) (x₁ x₂ x₃ x₄ : Fin d → ℤ), aux_sym_3072 x₁ = m → aux_sym_3072 x₂ = m →
  aux_sym_3072 x₃ = m → aux_sym_3072 x₄ = m → x₁ + x₂ = x₃ + x₄ →
    (x₁ + x₂) ⬝ᵥ (x₁ - x₃) = 0 ∧ (x₁ + x₂) ⬝ᵥ (x₁ - x₄) = 0 ∧ (x₁ - x₃) ⬝ᵥ (x₁ - x₄) = 0

def AuxNs5724 : Prop := ∀ (d : ℕ) (x y : Fin d → ℤ),
  0 ≤ aux_sym_552 x ∧ (∀ i, aux_sym_552 x ∣ x i) ∧ (x ≠ 0 → 0 < aux_sym_552 x ∧ aux_sym_552 (aux_sym_497 x) = 1) ∧
    x = aux_sym_552 x • aux_sym_497 x ∧ aux_sym_3072 (aux_sym_497 (-x)) = aux_sym_3072 (aux_sym_497 x) ∧
    (x ⬝ᵥ y = 0 ↔ aux_sym_497 x ⬝ᵥ y = 0 ∨ x = 0) ∧ aux_sym_3072 (aux_sym_497 x) ≤ aux_sym_3072 x

def AuxNs226 : Prop := ∀ (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (K : ℝ)
  (a : (Fin d → ℤ) → ℂ),
  (∀ p ∈ finsetDef_77 d n, ∀ q ∈ finsetDef_77 d n, ({aux_sym_4713 : (Fin d → ℤ) × (Fin d → ℤ) |
    aux_sym_4713.1 ∈ finsetDef_77 d n ∧ aux_sym_4713.2 ∈ finsetDef_77 d n ∧ R p q aux_sym_4713.1 aux_sym_4713.2}.ncard : ℝ) ≤ K) →
  (∀ r ∈ finsetDef_77 d n, ∀ s ∈ finsetDef_77 d n, ({aux_sym_9366 : (Fin d → ℤ) × (Fin d → ℤ) |
    aux_sym_9366.1 ∈ finsetDef_77 d n ∧ aux_sym_9366.2 ∈ finsetDef_77 d n ∧ R aux_sym_9366.1 aux_sym_9366.2 r s}.ncard : ℝ) ≤ K) →
  complexNormSumDef_9 d n R a ≤ K * complexNormSumDef_2 d n a ^ 2

def complexDef_111 : Prop := ∀ (d n : ℕ) (R S : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
  (a : (Fin d → ℤ) → ℂ),
  ((∀ x₁ x₂ x₃ x₄, R x₁ x₂ x₃ x₄ → S x₁ x₂ x₃ x₄) → complexNormSumDef_9 d n R a ≤ complexNormSumDef_9 d n S a) ∧
  complexNormSumDef_9 d n (fun x₁ x₂ x₃ x₄ => R x₁ x₂ x₃ x₄ ∨ S x₁ x₂ x₃ x₄) a ≤ complexNormSumDef_9 d n R a + complexNormSumDef_9 d n S a ∧
  complexNormSumDef_9 d n (fun x₁ x₂ x₃ x₄ => R x₁ x₃ x₂ x₄) a = complexNormSumDef_9 d n R a

def AuxNs252 : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ),
  complexNormSumDef_9 d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄)) a ≤
    3 * complexNormSumDef_2 d n a ^ 2

def auxDef_67 : Prop := ∀ (d : ℕ) (x₁ x₂ x₃ x₄ : Fin d → ℤ), x₁ + x₂ = x₃ + x₄ →
  (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄) ∨ auxDef_4045 (x₁ + x₂) (x₁ - x₃) (x₁ - x₄) ∨
    auxDef_4045 (x₁ - x₃) (x₁ + x₂) (x₁ - x₄) ∨ auxDef_4045 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)

def AuxNs3123 : Prop := ∀ C : ℝ → ℝ, auxDef_4977 C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  complexNormSumDef_9 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ auxDef_4045 (x₁ + x₂) (x₁ - x₃) (x₁ - x₄)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * complexNormSumDef_2 4 n a ^ 2

def complexDef_420 : Prop := ∀ C : ℝ → ℝ, auxDef_4977 C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  complexNormSumDef_9 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ auxDef_4045 (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * complexNormSumDef_2 4 n a ^ 2

def complexDef_545 : Prop := ∀ C : ℝ → ℝ, auxDef_4977 C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ),
  1 ≤ n → complexNormSumDef_9 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ auxDef_4045 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * complexNormSumDef_2 4 n a ^ 2

end aux_sym_5167.AuxNs6785.aux_sym_5642
