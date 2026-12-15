module
public import Proofs.ArtinGalois.PolynomialRingsNs14Subst
public import Proofs.PolynomialRings.PolynomialRingsNs44MvpolyPoly944

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
open AbcStatement NumberField MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14
open Fintype (card)

open Classical in
def mvpolyPolyDef_318 (X : ComplexAnalyticNs64) {τ : Type} (S : MatrixLinearStateNs (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) :
    S.γ ⊕ τ → MvPolynomial ((Fin X.m ⊕ Fin X.s) ⊕ (S.γ ⊕ τ)) ℤ :=
  Sum.elim
    (fun j => if h : ∃ k, a k = j then MvPolynomial.X (.inr (.inl j)) - MvPolynomial.X (.inl (.inl h.choose))
      else if j ∈ S.U then 0 else rename (fun l => Sum.inr (Sum.inl l)) (S.H j))
    (fun t => if (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T then 0 else
      rename (Sum.elim (fun l => Sum.inr (Sum.inl l)) (Sum.elim (fun i => Sum.inl (Sum.inr i)) fun t' => Sum.inr (Sum.inr t')))
        (S.R (.inr t)))

open Classical in
def mvpolyPolyDef_1170 (X : ComplexAnalyticNs64) {τ : Type} [Fintype τ] (S : MatrixLinearStateNs (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) : Finset (S.γ ⊕ τ) :=
  (S.U.filter fun j => ∀ k, a k ≠ j).disjSum (Finset.univ.filter fun t => (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T)

def polynomialRingsDef_412 (X : ComplexAnalyticNs64) {τ : Type} (S : MatrixLinearStateNs (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : X.γ ⊕ S.γ → K' :=
  Sum.elim (algebraMap X.K K' ∘ X.c) fun j => x' (.inl j)

def polynomialRingsDef_938 {σ τ : Type} (S : MatrixLinearStateNs σ) {K' : Type} (x' : S.γ ⊕ τ → K') : S.U → K' := fun j => x' (.inl j)

def polynomialRingsDef_384 (X : ComplexAnalyticNs64) {τ : Type} (S : MatrixLinearStateNs (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : S.T → K' := fun i => Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr) i

def polynomialRingsDef_368 (X : ComplexAnalyticNs64) {τ : Type} (S : MatrixLinearStateNs (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : S.U ⊕ S.T → K' :=
  Sum.elim (polynomialRingsDef_938 S x') (polynomialRingsDef_384 X S x')

def PolynomialRingsNs848 : Prop := ∀ (X : ComplexAnalyticNs64) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : MatrixLinearStateNs (Fin X.s ⊕ τ)) (c : S.γ → ℚ)
  (a : Fin X.m ↪ S.γ), S.ArtinGaloisNs1958 c (Sum.elim (X.z.val ∘ X.T) ω) → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
    IsMvpolyPolyPropPred238 (mvpolyPolyDef_1170 X S a) (fun i => subst (X.z.val ∘ X.y) (mvpolyPolyDef_318 X S a i)) (Sum.elim c ω)

def IsPolynomialRingsEqPred1436 : Prop := ∀ (X : ComplexAnalyticNs64) (g : ℕ), X.PolynomialRingsNs10 g → Subfield.closure (X.z.A : Set X.K) = ⊤

def IsPolynomialRingsLePred170 : Prop := Field.PolynomialRingsNs2248 → ∀ (G : ℕ → ℕ), PolynomialRingsNs10.ArtinGaloisNs90 G → ∀ (X : ComplexAnalyticNs64) (g : ℕ) (τ : Type)
  [Fintype τ] (ω : τ → ℚ) (S : MatrixLinearStateNs (Fin X.s ⊕ τ)) (c : S.γ → ℚ) (a : Fin X.m ↪ S.γ) (K' : Type) [Field K']
  [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K') (z' : CoreArithmeticNs62 K' ℚ), X.s + card τ ≤ 2 * g → S.PolynomialRingsNs10 g →
  S.ArtinGaloisNs1958 c (Sum.elim (X.z.val ∘ X.T) ω) → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
  (∀ f ∈ X.z.A, algebraMap X.K K' f ∈ z'.A ∧ z'.val (algebraMap X.K K' f) = X.z.val f) →
  (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = Sum.elim c ω i) →
  (∀ i ∉ mvpolyPolyDef_1170 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (mvpolyPolyDef_318 X S a i) = 0) →
    (∀ j, AlgOfSize (G (3 * g)) (polynomialRingsDef_938 S x') (x' (.inl j))) ∧ ∀ l, AlgOfSize (G (3 * g)) (polynomialRingsDef_368 X S x') (x' l)

def IsPolynomialRingsEqZeroPred2 : Prop := ∀ (X : ComplexAnalyticNs64) (g : ℕ) (τ : Type) [Fintype τ] (S : MatrixLinearStateNs (Fin X.s ⊕ τ))
  (a : Fin X.m ↪ S.γ) (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K'), X.PolynomialRingsNs10 g →
  (∀ i, Sum.inl i ∈ S.T) → (∀ k, a k ∈ S.U) →
  (∀ i ∉ mvpolyPolyDef_1170 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (mvpolyPolyDef_318 X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : mvpolyPolyDef_1170 X S a => x' t) → AlgebraicIndependent ℚ (polynomialRingsDef_368 X S x')

def IsPolynomialRingsEqPred1280 : Prop := ∀ (X : ComplexAnalyticNs64) (g : ℕ), X.PolynomialRingsNs10 g → ∀ k, IsAlgebraic (gen (X.c ∘ X.j)) (X.c k)

def ArtinGaloisNs2136 : Prop := ∀ (K K' ι : Type) [Field K] [Field K'] [CharZero K'] [Algebra K K'] (x : ι → K'),
  IntermediateField.adjoin K (Set.range x) = ⊤ → ∀ u : Derivation ℚ K' K', (∀ f, u (algebraMap K K' f) = 0) →
    (∀ i, u (x i) = 0) → u = 0

def PolynomialRingsNs1262 : Prop := ∀ (g g' : ℕ) (τ τ' K K' : Type) [CommRing K] [CommRing K'] (φ : K →+* K') (e : τ → τ')
  (y : τ → K) (y' : τ' → K') (x : K), Function.Injective e → (∀ t, y' (e t) = φ (y t)) → g ≤ g' →
    AlgOfSize g y x → AlgOfSize g' y' (φ x)

def ArtinGaloisNs2164 : Prop := Field.PolynomialRingsNs44.PolynomialRingsStruct186 → IsPolynomialRingsEqZeroPred2 → IsPolynomialRingsEqPred1280 →
  PolynomialRingsNs1262 → ∀ (X : ComplexAnalyticNs64) (g e : ℕ) (τ : Type) [Fintype τ] (S : MatrixLinearStateNs (Fin X.s ⊕ τ)) (a : Fin X.m ↪ S.γ)
  (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K'), X.PolynomialRingsNs10 g → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U) →
  (∀ i ∉ mvpolyPolyDef_1170 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (mvpolyPolyDef_318 X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : mvpolyPolyDef_1170 X S a => x' t) → IntermediateField.adjoin X.K (Set.range x') = ⊤ →
  (∀ j, AlgOfSize e (polynomialRingsDef_938 S x') (x' (.inl j))) → (∀ l, AlgOfSize e (polynomialRingsDef_368 X S x') (x' l)) →
    IsTranscendenceBasis (gen (polynomialRingsDef_412 X S x')) (polynomialRingsDef_384 X S x')

def PolynomialRingsNs162 : Prop := AbelianHeightsStruct214 → IsPolynomialRingsEqZeroPred2 → ArtinGaloisNs2136 → PolynomialRingsNs1262 → ∀ (X : ComplexAnalyticNs64)
  (g e : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : MatrixLinearStateNs (Fin X.s ⊕ τ)) (c : S.γ → ℚ) (a : Fin X.m ↪ S.γ)
  (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K') (z' : CoreArithmeticNs62 K' ℚ), X.PolynomialRingsNs10 g →
  card τ ≤ g → S.PolynomialRingsNs10 g → 8 * g ≤ e → (∀ i, Sum.inl i ∈ S.T) → (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
  MatrixLinearNs82 z' → (∀ f ∈ X.z.A, algebraMap X.K K' f ∈ z'.A ∧ z'.val (algebraMap X.K K' f) = X.z.val f) →
  (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = Sum.elim c ω i) →
  (∀ i ∉ mvpolyPolyDef_1170 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (mvpolyPolyDef_318 X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : mvpolyPolyDef_1170 X S a => x' t) → IntermediateField.adjoin X.K (Set.range x') = ⊤ →
  (∀ l, AlgOfSize e (polynomialRingsDef_368 X S x') (x' l)) → IsTranscendenceBasis (gen (polynomialRingsDef_412 X S x')) (polynomialRingsDef_384 X S x') →
    ∃ (X' : ComplexAnalyticNs64) (ε : ComplexAnalyticNs64.ArtinGaloisDefsNs X X'), ε.IsWittSubspaceExistsPred58 ω ∧ X'.PolynomialRingsNs10 e ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.IsWittSubspaceLePred144 h J → (∀ t, ht (ω t) ≤ h * J) → X'.IsWittSubspaceLePred144 h J) ∧
      ∀ e' r, X'.ArtinGaloisNs346 e' r → Exceptional e' (S.ncard_supp_eq_zero_of_lin_indep_lem c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        IsMvpolyPolyExistsPred246 e' r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
