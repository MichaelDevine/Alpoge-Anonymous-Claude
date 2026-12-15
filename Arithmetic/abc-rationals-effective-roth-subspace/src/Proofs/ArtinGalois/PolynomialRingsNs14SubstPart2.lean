import Proofs.WittSubspace.MatrixLinearNs1236MatrixLinearNs82

section

noncomputable section
namespace ExplicitBounds.MatrixLinearNs1236.PolynomialRingsNs14
open Arithmetic2 Arithmetic2.V _root_.AbcStatement NumberField MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def IsMvpolyPolyExistsPred24 : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F]
    [Fintype ι] (z : Arithmetic2.V.CoreArithmeticNs62 K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → IsMvpolyPolyPropPred238 T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : Arithmetic2.V.CoreArithmeticNs62 K' F),
      MatrixLinearNs82 z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
      (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

def PolynomialRingsNs1760 : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F]
    [CharZero F] [Algebra R F]
  (T T₀ : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), IsMvpolyPolyPropPred238 T ρ x →
  (∃ x' : T → F, (∀ t : T, (t : ι) ∈ T₀ → x' t = x t) ∧ aeval x' μ ≠ 0) →
    aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), (j : ι) ∉ T₀ ∧ ℓ.length ≤
      μ.totalDegree ∧ IsMvpolyPolyPropPred238 (T.erase j)
          (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def WittSubspaceWeightNs2 (X : ComplexAnalyticNs64) {τ : Type} [Fintype τ] (ω : τ → ℚ) (S : WittSubspaceNs86.WittSubspaceNs1090 (Fin X.s ⊕
    τ))
    (c : S.γ → ℚ) : Prop :=
  S.IsWittSubspacePropPred c (Sum.elim (X.z.val ∘ X.T) ω) ∧ (∀ i, .inl i ∈ S.T) ∧
    ∃ a : Fin X.m ↪ S.γ, ∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))

def IsArtinGaloisExistsPred574 : Prop := ∀ (X : ComplexAnalyticNs64) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
    (S : WittSubspaceNs86.WittSubspaceNs1090 (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.PolynomialRingsNs10 g → card τ ≤ g → S.AbelianHeightsNs38 g → WittSubspaceWeightNs2 X ω S c →
    ∃ (X' : ComplexAnalyticNs64) (ε : ComplexAnalyticNs64.ArtinGaloisDefsNs X X'), ε.IsWittSubspaceExistsPred58 ω ∧ X'.PolynomialRingsNs10 (G g) ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.IsWittSubspaceLePred144 h J → (∀ t, ht (ω t) ≤ h * J) → X'.IsWittSubspaceLePred144 h J) ∧
      ∀ e r, X'.ArtinGaloisNs346 e r → Exceptional e (S.wittSubspaceDef_536 c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        IsMvpolyPolyInfPlaceExistsPred10 e r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i

def IsCardSumExistsPred22 : Prop := ∀ (X : ComplexAnalyticNs64) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
    (S : WittSubspaceNs86.WittSubspaceNs1090 (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.s + card τ ≤ g → S.AbelianHeightsNs38 g → WittSubspaceWeightNs2 X ω S c →
    (Exceptional g (S.wittSubspaceDef_536 c (Sum.elim (X.z.val ∘ X.T) ω)) → X.ArtinGaloisNs346 g (G g * (1 + ∑ k, ht (c
        k))) ∨
      ∃ (S' : WittSubspaceNs86.WittSubspaceNs1090 (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.AbelianHeightsNs38 (G g) ∧
          WittSubspaceWeightNs2 X ω S' c' ∧
        (∀ k', ∃ k, c' k' = c k) ∧ (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (IsMvpolyPolyInfPlaceExistsPred10 g r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i) → X.ArtinGaloisNs346 g r ∨
      ∃ (S' : WittSubspaceNs86.WittSubspaceNs1090 (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.AbelianHeightsNs38 (G g) ∧
          WittSubspaceWeightNs2 X ω S' c' ∧
        (∀ k', (∃ k, c' k' = c k) ∨ ht (c' k') ≤ r) ∧ S'.T.card < S.T.card

def IsCardExistsPred12 : Prop := ∀ (X : ComplexAnalyticNs64) (g g' : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
  (S : WittSubspaceNs86.WittSubspaceNs1090 (Fin X.s ⊕ τ)) (c : S.γ → ℚ), X.PolynomialRingsNs10 g → X.IsWittSubspaceLePred144 g J → card τ ≤ g
      →
      (∀ t, ht (ω t) ≤ g * J) → S.AbelianHeightsNs38 g →
  WittSubspaceWeightNs2 X ω S c → g ≤ g' → X.ArtinGaloisNs60 (G' g') J → (∀ k, G' g' * ht (c k) ≤ J) →
    X.ArtinGaloisNs346 (G' g) (J / (g' + 1)) ∨ X.IsWittSubspaceExistsPred204 G ω g (G' g) J ∨
      ∃ (S' : WittSubspaceNs86.WittSubspaceNs1090 (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.AbelianHeightsNs38 (G' g) ∧
          WittSubspaceWeightNs2 X ω S' c' ∧
        (∀ k, (g' + 1) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card

def _root_.Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14.IsMvpolyPolySumExistsPred12 : Prop :=
  ∀ (g : ℕ) (F π μ ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
    (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, Bounded2 g (A m l)) →
    (∃ a : ι → F, a ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * a l = 0) →
    ∃ a : ι → F, a ≠ 0 ∧ (∀ l, ht (a l) ≤ G g * (1 + ∑ k, ht (p k))) ∧
      ∀ m, ∑ l, aeval p (A m l) * a l = 0

def _root_.Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14.IsMvpolyPolySumLePred4 : Prop :=
  ∀ (g : ℕ) (F π ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F),
    card ι ≤ g → (∀ i, Bounded2 g (ρ i)) → IsMvpolyPolyPropPred238 T (fun i => subst p (ρ i)) x →
    ∀ l, IsMvpolyPolyInfPlaceExistsPred10 (G g) (G g * (1 + ∑ k, ht (p k)))
      fun o : Option T => o.elim (x l) fun t => x t

def _root_.Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14.IsSumEqPred18 : Prop :=
  ∀ (X : ComplexAnalyticNs64) (g b : ℕ) (t : Fin b → X.K) (r J : ℝ), X.SchemesCurvesNs180 g (G g) J →
    AlgebraicIndependent X.κ t → (∀ k, AlgOfSize g X.y (t k)) →
    IsMvpolyPolyInfPlaceExistsPred10 g r (X.z.val ∘ t) →
    IsMvpolyPolyInfPlaceExistsPred10 (G g) (G g * (1 + r + ∑ k, ht (X.z.val (X.c k)))) (X.z.val ∘ X.T)

def PolynomialRingsNs404 : Prop := ∃ X : ComplexAnalyticNs64, ∀ (G : ℕ → ℕ) (g : ℕ) (J : ℝ), G g ≤ J → X.IsMatrixLinearPropPred40 G g J

def IsArtinGaloisEqPred600 : Prop := WittSubspaceStruct112 → IsMvpolyPolyExistsPred24 → WittSubspaceNs86.Field.PolynomialRingsNs2248
    → ∀ G G', Lift G G' →
  PolynomialRingsNs10.CoreArithmeticNs134 G → IsArtinGaloisExistsPred574 G'
def IsArtinGaloisEqPred1090 : Prop := PolynomialRingsNs1760 → ∀ G G', Lift G G' → Arithmetic2.V.EffectiveForm.IsSumLePred28 G →
    IsCardSumExistsPred22 G'
def IsArtinGaloisEqPred98 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → IsArtinGaloisExistsPred574 G → IsCardSumExistsPred22 G → IsCardExistsPred12 G G'
def IsArtinGaloisEqPred382 : Prop := ∀ G H G', CoreArithmeticNs78 1 H G' → IsCardExistsPred12 G H → Arithmetic2.V.MatrixLinearNs768.IsWittSubspaceLePred G G'
def MatrixLinearNs214 : Prop := ∀ G G', Lift G G' → Arithmetic2.V.EffectiveForm.IsSumLePred28 G →
  Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14.IsMvpolyPolySumExistsPred12 G'
def AbelianHeightsNs124 : Prop := ∀ G G', Lift G G' → Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14.IsMvpolyPolySumExistsPred12 G →
  Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14.IsMvpolyPolySumLePred4 G'
def MatrixLinearNs716 : Prop := Arithmetic2.V.MatrixLinearNs2526.PolynomialRingsStruct130 → WittSubspaceNs430.WittSubspaceNs58.SumStruct56 →
  ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → SchemesCurvesNs258 G → Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14.IsMvpolyPolySumLePred4 G →
    Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14.IsSumEqPred18 G'

end ExplicitBounds.MatrixLinearNs1236.PolynomialRingsNs14
