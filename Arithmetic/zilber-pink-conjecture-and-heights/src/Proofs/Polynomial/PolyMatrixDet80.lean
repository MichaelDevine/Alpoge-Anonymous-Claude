import Proofs.MvPolynomial.MvpolyPolyMatrix244
import Proofs.IntermediateField.IntermediateFieldDetComplex
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix
open Lie (AuxNs120)
def subringComplexDef_12 : Prop := ∀ n l (H : aux_sym_7836.AuxNs4060 n l), aux_sym_5566.Std H → aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 l).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 H))) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (N : ℕ) => 0 < N ∧ (∀ g : aux_sym_5046 n ℂ, AuxNs120 H.L g → g ^ N ∈ aux_sym_5566.G H ⊤ ⊤ ∧
  ∀ k ∈ aux_sym_5566.G H ⊤ (⊤ : Subring ℂ), g * k * g⁻¹ ∈ aux_sym_5566.G H ⊤ ⊤) ∧
  ∃ cl : aux_sym_5046 n ℂ → Fin N, ∀ g g', AuxNs120 H.L g → AuxNs120 H.L g' → cl g = cl g' → g * g'⁻¹ ∈ aux_sym_5566.G H ⊤ ⊤
def polyDetSubmonoidDef : Prop := ∀ n (L : MatrixSumStruct n), (aux_sym_9261 L ℚ).det ≠ 0 → aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 n).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 L)) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => 0 < c ∧ ∀ (K : Type) [Field K] [CharZero K] (h : aux_sym_3583 n K) (z : K),
  z ≠ 0 → (∃ s : Finset ℤ, Polynomial.aeval (ad L K h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0) →
  ∃ τ ∈ Submonoid.closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = IsNilpotent.exp (ad L K x)},
    ∀ (x : aux_sym_3583 n K) (i : ℤ), ad L K h *ᵥ x = (i : K) • x → τ *ᵥ x = z ^ (c * i) • x
end aux_sym_6671.aux_sym_4504
