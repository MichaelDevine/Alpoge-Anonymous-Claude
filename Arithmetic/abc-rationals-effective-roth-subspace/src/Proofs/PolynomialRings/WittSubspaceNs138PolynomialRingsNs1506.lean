import Proofs.WittSubspace.WittSubspaceNs138AtPrimeWittSubspaceAt
import Proofs.WittSubspace.WittSubspaceNs86MvpolyPolyLe
import Proofs.ArtinGalois.PolynomialRingsNs14SubstPart2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 Arithmetic2.V MvPolynomial NumberField _root_.AbcStatement Arithmetic2.V.EffectiveForm
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def PolynomialRingsNs1506 : Prop := ∀ (g : ℕ) (κ π μ ι : Type) [Field κ] [Fintype ι] (p : π → κ)
  (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, Bounded2 g (A m l)) →
    (∃ y : ι → κ, y ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * y l = 0) → ∃ y : ι → MvPolynomial π ℤ,
      (∀ l, Bounded2 (G g) (y l)) ∧ (∃ l, aeval p (y l) ≠ 0) ∧ ∀ m, ∑ l,
          aeval p (A m l) * aeval p (y l) = 0

def PolynomialRingsNs1758 : Prop := ∀ (g : ℕ) (κ K π ι : Type) [Field κ] [Field K] [CharZero K]
    [Algebra κ K] [Fintype ι]
  (p : π → κ) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ)
  (x : ι → K),
  card ι ≤ 2 * a → (∀ i, Bounded2 g (ρ i)) → Bounded2 g h → IsMvpolyPolyPropPred238 T
      (fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst p (ρ i)) x →
    ∃ P : MvPolynomial (π ⊕ Option T) ℤ, Bounded2 (G g) P ∧ MatrixLinearNs1236.PolynomialRingsNs14.subst p P ≠ 0 ∧
      aeval (fun o : Option T => o.elim (aeval x (MatrixLinearNs1236.PolynomialRingsNs14.subst p h)) fun t => x t)
          (MatrixLinearNs1236.PolynomialRingsNs14.subst p P) = 0

def IsMvpolyPolyCoeffExistsPred44 : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  (P W : MvPolynomial ι F) (h : ℝ), card ι ≤ 2 * a + 1 → P ≠ 0 → P.totalDegree ≤ g →
    (∀ α, ht (P.coeff α) ≤ h) → W ∣ P → (∃ α, W.coeff α = 1) → ∀ α, ht (W.coeff α) ≤ G g * (1 + h)

def IsPolynomialRingsPropPred8 {γ γ' F : Type} [Fintype γ'] [Field F] [NumberField F] (c : γ → F) (c' : γ' → F)
    (j : γ → γ') (e : ℕ)
    (h : ℝ) : Prop := c' ∘ j = c ∧ card γ' ≤ e ∧ ∀ k, ht (c' k) ≤ h

def AbelianHeightsNs20 : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [NumberField F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
      card γ ≤ g →
  (∀ i, Bounded2 g (ρ i)) → IsMvpolyPolyPropPred238 (Finset.univ.map e)
      (fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst c (ρ i)) x →
    AlgebraicIndependent F (x ∘ e) → ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (j : γ → γ')
        (θ : MvPolynomial (γ' ⊕ ι) ℤ)
      (W B : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
      (A : ι → Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)),
      IsPolynomialRingsPropPred8 c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧ Bounded2 (G g) θ ∧ PolynomialRingsNs1488 (G g) W ∧
          PolynomialRingsNs1488 (G g) B ∧
      (∀ l, PolynomialRingsNs1488 (G g) (A l)) ∧ W.Monic ∧
      let c'' := algebraMap F K ∘ c'
      let ϑ := mvpolyPolyDef_56 c'' x θ
      mvpolyPolyDef_1012 c'' (x ∘ e) ϑ W = 0 ∧ ExplicitBounds.ArtinGaloisNs3096.IsMvpolyPolyPropPred4 c'' (x ∘ e) ϑ W ∧
          mvpolyPolyDef_1012 c'' (x ∘ e) ϑ B ≠ 0 ∧
        ∀ l, mvpolyPolyDef_1012 c'' (x ∘ e) ϑ B * x l = mvpolyPolyDef_1012 c'' (x ∘ e) ϑ (A l)

def PolynomialRingsNs1234 : Prop := ∀ (g : ℕ) (K γ ι : Type) [Field K] (c : γ → K) (t : ι → K) (ϑ : K)
  (W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic → PolynomialRingsNs1488 g W → PolynomialRingsNs1488 g b →
      mvpolyPolyDef_1012 c t ϑ W = 0 →
  ExplicitBounds.ArtinGaloisNs3096.IsMvpolyPolyPropPred4 c t ϑ W → mvpolyPolyDef_1012 c t ϑ b ≠ 0 →
    ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (b' : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), Bounded2 (G g) q ∧
        PolynomialRingsNs1488 (G g) b' ∧ mvpolyPolyDef_56 c t q ≠ 0 ∧ mvpolyPolyDef_56 c t q =
            mvpolyPolyDef_1012 c t ϑ b' * mvpolyPolyDef_1012 c t ϑ b

def IsMvpolyPolySumNeZeroPred8 : Prop := ∀ (g s : ℕ) (F γ ι Ψ : Type) [Field F] [NumberField F] [Fintype γ]
    [Fintype ι] [Fintype Ψ]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ)
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  0 < s → card ι ≤ a → card γ + card Ψ ≤ g → (∀ i, Bounded2 g (ρ i)) →
  IsMvpolyPolyPropPred238 (Finset.univ.map e) (fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst c (ρ i)) x → (∀ l, x l ≠ 0) →
  (∀ f, Bounded2 g (num f) ∧ Bounded2 g (den f) ∧ mvpolyPolyDef_56 c x (num f) ≠ 0 ∧ mvpolyPolyDef_56 c x
      (den f) ≠ 0) →
    IsMvpolyPolyInfPlaceExistsPred10 (G g) (G g * (1 + ∑ k, ht (c k))) (x ∘ e) ∨
    ∃ (γ' Φ : Type) (_ : Fintype γ') (_ : Fintype Φ) (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ' s Φ Unit) (c' : γ'
        → F)
        (j : γ → γ') (ϑ : F)
      (v : Φ → F) (co : ι → Φ) (sym : Ψ → Φ), IsPolynomialRingsPropPred8 c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧
      CoreArithmeticModelNs (G g) 𝓜 (ExplicitBounds.ArtinGaloisNs3096.primePrimeDef c') ∧ WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 c' (x ∘ e) ϑ v
          ∧ v ∘ co = x ∧
      (∀ f, ht (v f) ≤ G g * (1 + ∑ k, ht (c k) + ∑ l, ht (x l))) ∧
      ∀ (S : Type) [CommRing S] (c'' : γ' → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
        IsMvpolyPolyPropPred66 (ExplicitBounds.ArtinGaloisNs3096.primePrimeDef c') c'' → WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 c''
            T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (mvpolyPolyDef_56 (c'' ∘ j) (v' ∘ co) (den f)) ∧
            v' (sym f) * mvpolyPolyDef_56 (c'' ∘ j) (v' ∘ co) (den f) = mvpolyPolyDef_56 (c'' ∘ j) (v' ∘
                co) (num f)) ∧
          ∀ h, Bounded2 g h → mvpolyPolyDef_56 c x h = 0 → mvpolyPolyDef_56 (c'' ∘ j) (v' ∘ co) h = 0

def IsPolynomialRingsEqPred690 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → PolynomialRingsNs1506 G → PolynomialRingsNs1758 a G'
def IsPolynomialRingsEqPred1302 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → Arithmetic2.V.EffectiveForm.Lang.AbelianHeightsNs158 G →
    Arithmetic2.V.EffectiveForm.IsSumLePred28 G →
    IsMvpolyPolyCoeffExistsPred44 a G'
def PolynomialRingsNs626 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → Arithmetic2.V.EffectiveForm.IsSumLePred28 G →
    PolynomialRingsNs1758 a G →
    IsMvpolyPolyCoeffExistsPred44 a G → AbelianHeightsNs20 a G'
def IsPolynomialRingsEqPred744 : Prop := MatrixLinearNs1236.PolynomialRingsNs14.IsMvpolyPolyExistsPred24 → ExplicitBounds.ArtinGaloisNs3096.ArtinGaloisStruct378 →
    ExplicitBounds.ArtinGaloisNs3096.IsMvpolyPolyEqZeroPred8 → ∀ a G G',
  CoreArithmeticNs24 a G G' → Arithmetic2.V.EffectiveForm.IsSumLePred28 G → PolynomialRingsNs1758 a G → AbelianHeightsNs20 a G →
      PolynomialRingsNs1234 G →
      IsMvpolyPolySumNeZeroPred8 a G'

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
