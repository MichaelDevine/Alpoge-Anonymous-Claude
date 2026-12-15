import Proofs.MatrixLinear.MatrixLinearNs718
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs718
open IntermediateField Filter ArtinGaloisNs3042 Submodule Set
def ArtinGaloisStruct624 : Prop := ∀ (L σ : Type) [Field L] [CharZero L] [Fintype σ] [DecidableEq σ] (z : σ → L), (⊤ : IntermediateField ℚ L).FG →
  IsTranscendenceBasis ℚ z → (∃ D, MatrixLinearNs718 (k := ℚ) z D) ∧ ∀ z' D, MatrixLinearNs718 (k := ℚ) z' D → matrix_linear_eq_lem_128 D z ≠ 0
def PolynomialRingsStruct36 : Prop := ∀ (E L σ : Type) [Field E] [PolynomialRingsNs1660 E] [Field L] [IsAlgClosed L] [CharZero L] [Fintype σ] [DecidableEq σ] (ψ : E →+* L)
  (Z : σ → E) D₀ n D (y : Fin (n + 1) → L), MatrixLinearNs718 (k := ℚ) Z D₀ → SchemesCurvesNs954 ℚ D y → (∀ i, y i ∈ ψ.fieldRange) → ∃ j : E, j ≠ 0 ∧
    ∀ O u, ArtinGaloisNs1114 ℚ O u → IsInfPlaceFinPlaceExistsPred4 D u ≠ 0 ∧ ∃ u' i D', MatrixLinearNs718 (k := ℚ) u' D' ∧ CoreArithmeticNs1746 (O.comap ψ) u' i ∧
      O.valuation (ψ j) ≤ O.valuation (ψ (matrix_linear_eq_lem_128 D' Z * u' i) * IsInfPlaceFinPlaceExistsPred4 D u)
def IsAbsNeZeroPred40 : Prop := ∀ (Ω R ι ι' : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι] [Fintype ι'] (x : ι → R) (X : ι' → R) (s : ℕ), 0 < s →
  (∀ O, Over Ω O → valDef_34 O x ^ s ≤ valDef_34 O X) → (∀ j, X j ∈ span Ω (range x) ^ s) →
    ∀ᶠ c in atTop, span Ω (range x) ^ (s + c) ≤ span Ω (range X) * span Ω (range x) ^ c
def ValStruct46 : Prop := ∀ (Ω Y R : Type) [Field Ω] [CharZero Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R]
  [FiniteDimensional Y R] κ (y : Fin κ → Y) (g : R) (j : ℕ), AlgebraicIndependent Ω y → adjoin Ω (range y) = ⊤ →
  (∀ O : ValuationSubring R, Over Ω O → O.valuation g ≤ max 1 (valDef_34 O (algebraMap Y R ∘ y)) ^ j) →
    Algebra.trace Y R g ∈ span Ω (insert 1 (range y)) ^ j
end MatrixLinearNs2160.MatrixLinearNs718
