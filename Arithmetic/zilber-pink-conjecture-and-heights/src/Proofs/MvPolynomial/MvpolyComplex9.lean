import Proofs.MvPolynomial.MvpolyMatrixFinrank40
import Proofs.IntermediateField.IntermediateFieldMatrixComplex

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.U
open aux_sym_6671 aux_sym_6671.AuxStruct54 MvPolynomial
open aux_sym_3620 (AuxNs6792)

def auxDef_5166 : Prop := ∀ F, AuxStruct123 F → ∀ (D : AuxStruct54) (C : D.AuxNs171) R, aux_sym_2788 D R → AuxStruct65 C → auxDef_5787 D (C.θ 3) fun d => aux_sym_8270 F (d + R)
def auxDef_6458 : Prop := aux_sym_1448 → auxDef_4279 → AuxNs3165 → aux_sym_4376 → aux_sym_4729.F.schemeIntermediateFieldDef → aux_sym_4729.F.auxDef_9597 → auxDef_5166
def complexDef_396 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) b (c : ℕ → ℕ) (r : ℕ) (θ' : Fin r → aux_sym_2504 D.L D.y₀ → ℂ) ζ a, aux_sym_6058 b → AuxStruct196 C 3 b → a ≤ b → Monotone c →
  AuxNs400 D.L D.y₀ θ' 3 b ζ → aux_sym_4729.F.aux_sym_6157 D (C.θ 3) θ' ζ a → (∀ δ V, AuxNs6792 D.X (C.θ 3) Set.univ δ V → mvpolyComplexEvalDef_39 D (C.θ 3) Set.univ (c δ) V) →
  AuxNs6479 D.L D.y₀ (aux_sym_5807 D.L D.y₀ 3) fun δ => A 1 (c δ + b)
def aux_sym_7621 : Prop := ∀ n (L : MatrixSumStruct n), ∀ J ∈ aux_sym_8060 L, ∀ Λ Γ i (c : ℕ → ℕ), aux_sym_6058 i → AuxNs73 L J Λ i → AuxNs73 L J Γ i → Monotone c →
  AuxNs6479 L J Λ c → AuxNs6479 L J Γ fun δ => A 1 (c (A 1 (δ + i)) + i)
def auxDef_6071 : Prop := auxDef_5166 → AuxNs6788 → complexDef_396 → aux_sym_7621 → auxDef_5913 → ∀ F, AuxStruct123 F → auxDef_13442 F → auxDef_3690

end aux_sym_4729.U
