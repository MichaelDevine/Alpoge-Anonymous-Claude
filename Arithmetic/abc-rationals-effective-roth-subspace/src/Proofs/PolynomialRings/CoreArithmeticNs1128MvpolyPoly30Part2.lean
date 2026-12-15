import Proofs.PolynomialRings.WittSubspaceNs138PolynomialRingsNs1506
import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmetic1626

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs1128
open Arithmetic2 MvPolynomial Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.WittSubspaceNs138
open Fintype (card)

def mvpolyPolyDef_30 {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (x : ι → K) (t : Fin s → K) :
    ι ⊕ Option (Fin s) → MvPolynomial ι K :=
  Sum.elim X fun o => o.elim (∑ l, C (x l) * X l) fun i => C (t i)

def sumDef_458 {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (μ : ι → ℕ) (x : ι → K)
    (t : Fin s → K) :
    ι ⊕ Option (Fin s) → K :=
  Sum.elim (fun l => (μ l : K)) fun o => o.elim (∑ l, (μ l : K) * x l) t

variable (a : ℕ) (G : ℕ → ℕ)

def PolynomialRingsNs816 : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
  (∀ i, Bounded2 g (ρ i)) → IsMvpolyPolyPropPred238 (Finset.univ.map e)
      (fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst c (ρ i)) x →
    ∃ P : MvPolynomial (γ ⊕ (ι ⊕ Option (Fin s))) ℤ, Bounded2 (G g) P ∧ MatrixLinearNs1236.PolynomialRingsNs14.subst
        c P ≠ 0 ∧
      aeval (mvpolyPolyDef_30 x (x ∘ e)) (MatrixLinearNs1236.PolynomialRingsNs14.subst c P) = 0

def PolynomialRingsNs320 : Prop := ∀ (s : ℕ) (F K ι : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [Fintype ι]
  (W : MvPolynomial (ι ⊕ Option (Fin s)) F) (x : ι → K) (t : Fin s → K), W ≠ 0 →
      AlgebraicIndependent F t →
  aeval (mvpolyPolyDef_30 x t) W = 0 → ∃ (V : MvPolynomial (ι ⊕ Option (Fin s)) F) (μ : ι → ℕ), V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ (∀ l, μ l ≤ W.totalDegree) ∧ aeval (sumDef_458 μ x t) V = 0 ∧
    aeval (sumDef_458 μ x t) (pderiv (.inr none) V) ≠ 0 ∧
    ∀ l, x l * aeval (sumDef_458 μ x t) (pderiv (.inr none) V) =
        -aeval (sumDef_458 μ x t) (pderiv (.inl l) V)

def PolynomialRingsNs1652 : Prop := ∀ (s : ℕ) (F K : Type) [Field F] [Field K] [Algebra F K]
  (W : MvPolynomial (Option (Fin s)) F) (ϑ : K) (t : Fin s → K), W ≠ 0 → AlgebraicIndependent F t →
  aeval (fun o : Option (Fin s) => o.elim ϑ t) W = 0 → ∃ V :
    MvPolynomial (Option (Fin s)) F, V ∣ W ∧ (∃ α, V.coeff α = 1) ∧
        aeval (fun o : Option (Fin s) => o.elim ϑ t) V = 0 ∧ 0 < V.degreeOf none ∧
    ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < V.degreeOf none →
      b.eval₂ (aeval t).toRingHom ϑ = 0 → b = 0

def IsPolynomialRingsEqPred942 : Prop := ∀ a G, WittSubspaceNs1180 a G → PolynomialRingsNs1758 a G → PolynomialRingsNs816 a G^[2]

end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs1128
