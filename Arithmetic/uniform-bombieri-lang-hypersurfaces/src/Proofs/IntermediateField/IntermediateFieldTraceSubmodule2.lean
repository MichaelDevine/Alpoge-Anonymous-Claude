import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs7
set_option autoImplicit false

namespace AuxNs5267.aux_sym_2504
open IntermediateField Filter aux_sym_10583 Submodule Set
def auxDef_13417 : Prop := ∀ (L σ : Type) [Field L] [CharZero L] [Fintype σ] [DecidableEq σ] (z : σ → L), (⊤ : IntermediateField ℚ L).FG →
  IsTranscendenceBasis ℚ z → (∃ D, aux_sym_2504 (k := ℚ) z D) ∧ ∀ z' D, aux_sym_2504 (k := ℚ) z' D → aux_sym_211 D z ≠ 0
def auxDef_899 : Prop := ∀ (E L σ : Type) [Field E] [aux_sym_7723 E] [Field L] [IsAlgClosed L] [CharZero L] [Fintype σ] [DecidableEq σ] (ψ : E →+* L)
  (Z : σ → E) D₀ n D (y : Fin (n + 1) → L), aux_sym_2504 (k := ℚ) Z D₀ → AuxNs6671 ℚ D y → (∀ i, y i ∈ ψ.fieldRange) → ∃ j : E, j ≠ 0 ∧
    ∀ O u, AuxNs2529 ℚ O u → auxDef_7729 D u ≠ 0 ∧ ∃ u' i D', aux_sym_2504 (k := ℚ) u' D' ∧ aux_sym_4569 (O.comap ψ) u' i ∧
      O.valuation (ψ j) ≤ O.valuation (ψ (aux_sym_211 D' Z * u' i) * auxDef_7729 D u)
def auxDef_6409 : Prop := ∀ (Ω R ι ι' : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι] [Fintype ι'] (x : ι → R) (X : ι' → R) (s : ℕ), 0 < s →
  (∀ O, Over Ω O → aux_sym_9734 O x ^ s ≤ aux_sym_9734 O X) → (∀ j, X j ∈ span Ω (range x) ^ s) →
    ∀ᶠ c in atTop, span Ω (range x) ^ (s + c) ≤ span Ω (range X) * span Ω (range x) ^ c
def traceAlgHomDef_2 : Prop := ∀ (Ω Y R : Type) [Field Ω] [CharZero Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R]
  [FiniteDimensional Y R] κ (y : Fin κ → Y) (g : R) (j : ℕ), AlgebraicIndependent Ω y → adjoin Ω (range y) = ⊤ →
  (∀ O : ValuationSubring R, Over Ω O → O.valuation g ≤ max 1 (aux_sym_9734 O (algebraMap Y R ∘ y)) ^ j) →
    Algebra.trace Y R g ∈ span Ω (insert 1 (range y)) ^ j
end AuxNs5267.aux_sym_2504
