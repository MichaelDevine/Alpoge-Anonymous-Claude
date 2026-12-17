import Proofs.Scheme.SchemeIntermediateFieldNumberField2

namespace AuxNs2426

open NumberField Module

abbrev matrixFinsetDef_8 := ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Finset (AuxNs44 (Fin n → ℚ))

def computableListDef_13 (Φ : matrixFinsetDef_8) : Prop := ∃ F : (ℕ × List (List (List ℤ))) × List ℚ × ℕ → List (AuxNs44 (List ℚ)),
  Computable F ∧ ∀ n T δ b x, x ∈ F ((n, .ofFn fun i => .ofFn fun j => .ofFn (T i j)), .ofFn δ, b) ↔
    ∃ y ∈ Φ (n := n) T δ b, (y.1.map .ofFn, y.2.map (·.map (Prod.map .ofFn id))) = x

def auxDef_4464 (Φ : matrixFinsetDef_8) : Prop := ∀ (K : aux_decl_563) n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, AuxNs5886 β T → δ ≠ 0 →
  (∀ x ∈ Φ T (β.equivFun δ) b, (∃ A : AuxNs6036 K, AuxNs5676 (β.equivFun.symm ·) x A) ∧
    ∀ A : AuxNs6036 K, AuxNs5676 (β.equivFun.symm ·) x A → A.aux_decl_507 b δ ∧
      ∀ B : AuxNs6036 K, CategoryTheory.Iso B.toGrp A.toGrp → AuxNs5676 (β.equivFun.symm ·) x B) ∧
    ∀ A : AuxNs6036 K, A.aux_decl_507 b δ → ∃! x, x ∈ Φ T (β.equivFun δ) b ∧ AuxNs5676 (β.equivFun.symm ·) x A

end AuxNs2426
