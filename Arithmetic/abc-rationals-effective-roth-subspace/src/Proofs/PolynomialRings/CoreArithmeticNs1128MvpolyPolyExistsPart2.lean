import Proofs.PolynomialRings.WittSubspaceNs138PolynomialRingsNs1506

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs1128
open Arithmetic2 MvPolynomial NumberField _root_.AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.WittSubspaceNs138
  ExplicitBounds.ArtinGaloisNs3096
open Fintype (card)

def IsMvpolyPolyExistsPred240 : Prop := MatrixLinearNs1236.PolynomialRingsNs14.IsMvpolyPolyExistsPred24 →
    ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  IsMvpolyPolyPropPred238 (Finset.univ.map e) (fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : Arithmetic2.V.CoreArithmeticNs62 K F),
        MatrixLinearNs1236.MatrixLinearNs82 z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      IsMvpolyPolyPropPred238 (Finset.univ.map e)
          (fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst (algebraMap F K ∘ c) (ρ i)) x' ∧
          AlgebraicIndependent F (x' ∘ e)

def IsMvpolyPolySumNeZeroPred4 : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ]
    (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), Bounded2 g q → MatrixLinearNs1236.PolynomialRingsNs14.subst c q ≠
      0 →
    aeval t (MatrixLinearNs1236.PolynomialRingsNs14.subst c q) = 0 → IsMvpolyPolyInfPlaceExistsPred10 g ((g + 1) * (1 + ∑ k, ht (c
        k))) t

def PolynomialRingsMultivariateNs (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F]
    [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K)
      (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → Bounded2 g θ →
      PolynomialRingsNs1488 g W →
  PolynomialRingsNs1488 g B → (∀ l, PolynomialRingsNs1488 g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) →
      (∀ l, x l ≠ 0) →
  (∀ f, Bounded2 g (num f) ∧ Bounded2 g (den f) ∧ mvpolyPolyDef_56 (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    mvpolyPolyDef_56 (algebraMap F K ∘ c) x (den f) ≠ 0) →
  mvpolyPolyDef_1012 (algebraMap F K ∘ c) (x ∘ e) (mvpolyPolyDef_56 (algebraMap F K ∘ c) x θ) W = 0 →
  ExplicitBounds.ArtinGaloisNs3096.IsMvpolyPolyPropPred4 (algebraMap F K ∘ c) (x ∘ e) (mvpolyPolyDef_56 (algebraMap F K ∘ c) x θ) W
      →
  mvpolyPolyDef_1012 (algebraMap F K ∘ c) (x ∘ e) (mvpolyPolyDef_56 (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, mvpolyPolyDef_1012 (algebraMap F K ∘ c) (x ∘ e) (mvpolyPolyDef_56 (algebraMap F K ∘ c) x θ) B
      * x l =
    mvpolyPolyDef_1012 (algebraMap F K ∘ c) (x ∘ e) (mvpolyPolyDef_56 (algebraMap F K ∘ c) x θ) (A l))
        →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym
        : Ψ → Φ),
      CoreArithmeticModelNs (G^[4] g) 𝓜 (ExplicitBounds.ArtinGaloisNs3096.primePrimeDef c) ∧ 𝓜.W = W ∧
      WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 (algebraMap F K ∘ c) (x ∘ e) (mvpolyPolyDef_56 (algebraMap F K
          ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
        IsMvpolyPolyPropPred66 (ExplicitBounds.ArtinGaloisNs3096.primePrimeDef c) c'' → WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 c''
            T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (mvpolyPolyDef_56 c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * mvpolyPolyDef_56 c'' (v' ∘ co) (den f) = mvpolyPolyDef_56 c'' (v' ∘ co) (num
                f)) ∧
          ∀ h, mvpolyPolyDef_56 (algebraMap F K ∘ c) x h = 0 → mvpolyPolyDef_56 c'' (v' ∘ co) h = 0

def IsPolynomialRingsEqPred378 : Prop := ExplicitBounds.ArtinGaloisNs3096.ArtinGaloisStruct378 → ExplicitBounds.ArtinGaloisNs3096.IsMvpolyPolyEqZeroPred8 → ∀ a
    G, WittSubspaceNs1180 a G →
    PolynomialRingsNs1234 G → PolynomialRingsMultivariateNs G

end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs1128
