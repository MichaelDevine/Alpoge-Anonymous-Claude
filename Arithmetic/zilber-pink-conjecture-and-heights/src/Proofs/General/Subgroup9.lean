import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix26
import Proofs.Matrix.MatrixLinIndepSubgroupDefs

set_option autoImplicit false
namespace aux_sym_4729
open aux_sym_6671

def aux_sym_4554 (s : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ s ∧ q.den ≤ s

def auxDef_11244 {n g m : ℕ} {L : MatrixSumStruct n} {J₀ : Fin n → ℝ} (c : aux_sym_2281.aux_sym_280 L J₀ g m) (s : ℕ) : Prop :=
  g ≤ s ∧ m ≤ s ∧ (∀ i a b, aux_sym_4554 s (c.ρ i a b)) ∧ ∀ k a b, aux_sym_4554 s (c.z k a b)

def subgroupDef_32 : Prop := ∀ (n : ℕ) (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s g m : ℕ)
  (c : aux_sym_2281.aux_sym_280 L J₀ g m), J₀ ∈ aux_sym_8060 L → aux_sym_270 L s → AuxNs73 L J₀ Γ s → auxDef_11244 c s → (∃ J ∈ aux_sym_94 L J₀, ∀ i, |J i| ≤ s) →
    AuxNs6479 L J₀ Γ fun δ => ack 12 (δ + s + 1)

end aux_sym_4729
