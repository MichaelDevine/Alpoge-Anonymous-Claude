module
public import Proofs.PolynomialRings.WittSubspaceNs66MatrixLinearNs598

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Fintype (card)

def PolynomialRingsNs1412 : Prop := ∀ (γ σ S : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] (s r : ℕ)
  (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S) (ϑ : S)
  (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)), mvpolyPolyDef_1352 c t ϑ 𝒮.W = 0 →
  mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 → D (mvpolyPolyDef_1352 c t ϑ f) = 𝒮.MatrixLinearNs108 c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) f

def MvpolyPolyStruct306 : Prop := ∀ (κ : Type) [Field κ] (s : ℕ) (W f : Polynomial (MvPolynomial (Fin s) κ)), W.Monic →
  (∀ ϑ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)), Polynomial.aeval ϑ W = 0 →
    Polynomial.aeval ϑ f = 0) →
  ∀ (S : Type) [Field S] [Algebra κ S] (t : Fin s → S) (ϑ : S), W.eval₂ (aeval t).toRingHom ϑ = 0 →
    f.eval₂ (aeval t).toRingHom ϑ = 0

def PolynomialRingsNs282 : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r : ℕ) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → Ω) (t : Fin s → Ω) (ϑ : Ω), 𝒮.Regular2 c t ϑ →
  AlgebraicIndependent ℚ (𝒮.artinGaloisDef_50 c t ϑ ∘ .inl) → ∃ (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ)
    (D : Fin (card σ) → Derivation ℚ κ κ), κ.FG ∧ 𝒮.IsMvpolyPolySumExistsPred c t ϑ fun b k => (D b ⟨c k, hc k⟩ : Ω)

def PolynomialRingsNs1924 : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r : ℕ) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ)
  (c : γ → Ω) (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ) (D : Derivation ℚ κ κ), κ.FG → 𝒮.CoreArithmeticModelNs ρ c e →
  ∀ (S' : Type) [Field S'] [Algebra Ω S'] (t : Fin s → S') (ϑ : S'), 𝒮.Regular2 (algebraMap Ω S' ∘ c) t ϑ →
    𝒮.IsDerivSumEqZeroPred2 ρ (algebraMap Ω S' ∘ c) t ϑ fun k => algebraMap Ω S' (D ⟨c k, hc k⟩)

variable (a : ℕ) (G : ℕ → ℕ)

def ArtinGaloisRelationNs : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r g : ℕ) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → Ω)
  (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ) (D : Derivation ℚ κ κ), κ.FG → s ≤ card σ → card σ + r ≤ a →
  𝒮.PolynomialRingsNs10 ρ g → ∃ q : (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin (G g) → MvPolynomial (Fin s → σ ⊕ Fin r) Ω,
    (∀ I l k, (q I l k).totalDegree ≤ G g) ∧
    ∀ (S' : Type) [Field S'] [Algebra Ω S'] (t : Fin s → S') (ϑ : S'), let c' := algebraMap Ω S' ∘ c
      𝒮.Regular2 c' t ϑ → ∀ I y, 𝒮.mvpolyPolyMvpolyDef c' t ϑ I ≠ 0 →
        let v := 𝒮.polynomialRingsDef_630 c' t ϑ (Sum.elim (fun k => algebraMap Ω S' (D ⟨c k, hc k⟩)) y)
        (∀ j, v (I j) = 0) → ∀ l, v l ^ G g +
          ∑ k, aeval (fun I' => 𝒮.mvpolyPolyMvpolyDef c' t ϑ I' / 𝒮.mvpolyPolyMvpolyDef c' t ϑ I) (q I l k) * v l ^ (k : ℕ) = 0

def IsArtinGaloisEqPred1702 : Prop := MatrixLinearNs2526.PolynomialRingsStruct130 → PolynomialRingsNs1412 → PolynomialRingsNs282
def IsArtinGaloisEqPred1314 : Prop := MatrixLinearNs2526.PolynomialRingsStruct130 → MatrixLinearNs2526.PolynomialRingsStruct226 → PolynomialRingsNs1412 →
  MvpolyPolyStruct306 → PolynomialRingsNs1924
def IsArtinGaloisEqPred1616 : Prop := MatrixLinearNs2526.PolynomialRingsStruct376 → MatrixLinearNs2526.PolynomialRingsStruct130 → MatrixLinearNs2526.PolynomialRingsStruct226 →
  PolynomialRingsNs1412 → MvpolyPolyStruct306 → ∀ a G G', CoreArithmeticNs24 a G G' → MatrixLinearNs604 a G → ArtinGaloisRelationNs a G'

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
