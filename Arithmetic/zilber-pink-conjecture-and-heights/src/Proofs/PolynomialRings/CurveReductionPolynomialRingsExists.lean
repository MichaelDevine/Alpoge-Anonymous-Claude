import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.PolynomialRings.CurveReductionCoeffNatDegPart2
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.CurveReduction
open MvPolynomial

def IsPolynomialRingsExistsPred60 : Prop := ∀ m C : ℕ, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → m ≤ R₀ → C ≤ R₀ → ∃ C' : ℕ, C' ≤ CoreArithmeticNs1418.E 3 R₀ ∧
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
  2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
    (ev : mvpolyPolyDef_588 T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ ArtinGaloisNs80 S X (X ^ C) T ξ ev N
def IsMvpolyPolyAbsExistsPred50 : Prop := ∀ m C : ℕ, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → m ≤ R₀ → C ≤ R₀ → ∃ C' : ℕ, C' ≤ CoreArithmeticNs1418.E 5 R₀ ∧
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (i₀ : Fin m)
  (P : ℕ), S i₀ ≠ 0 → 2 ≤ P →
  (∃ (G : ℤ) (Q : MvPolynomial (Fin m) ℤ), G ≠ 0 ∧ |G| ≤ 2 ^ P ^ C' ∧ (G : F) = S i₀ * aeval S Q) ∨
  ∃ (n X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
    (ev : mvpolyPolyDef_588 T →+* F) (N : ℕ), n < m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ ArtinGaloisNs80 S X (X ^ C) T ξ ev N ∧
    ∃ Q : MvPolynomial (Fin m) ℤ, MatrixLinearNs1270 Q X (2 ^ X) ∧ T 0 = ξ i₀ * aeval ξ Q
def IsMvpolyPolyCardExistsPred4 : Prop := ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 0 R₀ ∧
  ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (δ : Derivation ℤ L L) (i₀ : σ), δ (T i₀) = T i₀ → (∀ i, i ≠ i₀ → δ (T i) = 0) →
  ∀ (u : L) (X : ℕ) (q : MvPolynomial (Option σ) ℤ) (Λ : Finset (ℕ × ℕ)), 2 ≤ X → CoreArithmeticNs1650 T u X (2 ^ X) → deg_ne_lem T u ≤ X →
    MatrixLinearNs1270 q X (2 ^ X) → Λ.card ≤ X → (∀ p ∈ Λ, p.1 ≤ X ∧ p.2 ≤ X) →
    CoreArithmeticNs1650 T (abelian_heights_lt_lem_46 T u ^ (2 * Λ.card) * polyDef_4 δ Λ (aeval (fun o : Option σ => o.elim u T) q)) (X ^ c) (2 ^ X ^ c)
def IsMvpolyPolyFinrankExistsPred52 : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 2 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (x : κ → L) (X₂ C D₀ M N₀ : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ) (O : ValuationSubring L)
    (MatrixLinearNs770 : IntermediateField (CoreArithmeticNs98 T) L) (B : Finset (MatrixLinearNs770 →ₐ[CoreArithmeticNs98 T] L)),
    MatrixLinearNs770 = IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x) → Module.finrank (CoreArithmeticNs98 T) MatrixLinearNs770 = N₀ → Fintype.card κ ≤ 2 ^ X₂ →
    (∀ i, CoreArithmeticNs1650 T (x i) X₂ (2 ^ X₂)) → ¬ X 0 ∣ J → J.totalDegree ≤ C →
    CoreArithmeticNs82 T MatrixLinearNs770 (T 0 * aeval T J) → Over (mvpolyPolyDef_146 T) (X 0) O → IsSaturated O B →
    M * B.card * ((n + 1) * D₀ + 2 * N₀ * X₂ + (C + 1) * M + 1) ^ n < N₀ * D₀ ^ (n + 1) →
    ∃ ψ : MatrixLinearNs770, ψ ≠ 0 ∧ CoreArithmeticNs1650 T (ψ : L) ((n + 1) * D₀ + 2 * N₀ * X₂) (2 ^ (X₂ + N₀ + D₀ + M + 2) ^ c) ∧
      ∀ ι ∈ B, O.valuation (ι ψ) ≤ O.valuation (T 0) ^ M

end MatrixLinearNs2372.CurveReduction
