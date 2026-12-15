module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

def IsCardExistsPred126 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K), (∀ i, AlgOfSize g E.y (c i)) →
  ∃ (s : Finset γ) (t : Finset E.τ), s.card + t.card = Fintype.card E.τ ∧
    AlgebraicIndependent ℚ (Sum.elim (fun i : s => c i) (fun i : t => E.y i)) ∧
    AlgebraicIndependent (gen c) (fun i : t => E.y i)

def MvpolyPolyLinIndepStruct8 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ γ κ ι : Type) [Fintype κ] [Fintype ι]
  (u : τ → K) (c : γ → K) (e : κ → K) (Q : MvPolynomial (τ ⊕ γ) ℤ) (P : Option ι → κ → MvPolynomial (τ ⊕ γ) ℤ)
  (v : Option ι → K) (b : ι → K), AlgebraicIndependent (gen c) u → LinearIndependent (gen (Sum.elim u c)) e →
  aeval (Sum.elim u c) Q ≠ 0 → (∀ m, aeval (Sum.elim u c) Q * v m = ∑ k, aeval (Sum.elim u c) (P m k) * e k) →
  (∀ j, b j ∈ gen c) → ((∑ j, b j * v (some j) = v none) ↔ ∀ (k : κ) (β : τ →₀ ℕ),
    ∑ j, b j * aeval c ((sumAlgEquiv ℤ τ γ (P (some j) k)).coeff β) = aeval c ((sumAlgEquiv ℤ τ γ (P none k)).coeff β))

section
variable (G : ℕ → ℕ)

def ArtinGaloisNs748 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (τ' : Type) [Fintype τ'] (y' : τ' → E.K) (x : E.K),
  Fintype.card τ' = Fintype.card E.τ → E.ConvexMeasureNs1988 g y' → AlgOfSize g E.y x → AlgOfSize (G g) y' x

def FinrankLogSumStruct : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (γ κ μ : Type) [Fintype γ] [Fintype κ] [Fintype μ]
  (w : γ → E.K) (e : κ → E.K) (v : μ → E.K), (∀ i, E.y i ∈ gen w) → E.ConvexMeasureNs1988 g w → E.ConvexMeasureNs1988 g e → Fintype.card μ ≤ g →
  (∀ m, AlgOfSize g E.y (v m) ∧ v m ∈ Submodule.span (gen w) (Set.range e)) →
    ∃ (Q : MvPolynomial γ ℤ) (P : μ → κ → MvPolynomial γ ℤ), Bounded2 (G g) Q ∧ (∀ m k, Bounded2 (G g) (P m k)) ∧
      aeval w Q ≠ 0 ∧ ∀ m, aeval w Q * v m = ∑ k, aeval w (P m k) * e k

end

def PolynomialRingsNs720 : Prop := ∀ G, WittSubspaceStruct6 G → ArtinGaloisNs748 fun g => G (g + 1)

def IsMatrixLinearEqPred1286 : Prop := IsPolynomialRingsLePred138 → CombinatoricsGraphNs518 → ∀ G, CoreArithmeticNs3170 G → IsSubmoduleSumExistsPred G → Quot G → FinrankLogSumStruct G^[4]

def IsMatrixLinearEqPred162 : Prop := IsPolynomialRingsLePred138 → CombinatoricsGraphNs518 → IsCardExistsPred126 → MvpolyPolyLinIndepStruct8 → ∀ G, CoreArithmeticNs3170 G →
  ArtinGaloisNs748 (fun g => G (g + 1)) → FinrankLogSumStruct G^[4] → WittSubspaceNs60 G → MatrixLinearNs724 G → Span G^[10]

def IsMatrixLinearEqPred1896 : Prop := IsPolynomialRingsLePred138 → CombinatoricsGraphNs518 → IsCardExistsPred126 → MvpolyPolyLinIndepStruct8 → PolynomialRingsNs720 →
  IsMatrixLinearEqPred1286 → IsMatrixLinearEqPred162 → IsPolynomialRingsEqPred952

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
