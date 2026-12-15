module
public import Mathlib

@[expose] public section

namespace Arithmetic2.V.EffectiveForm
open MvPolynomial

def CoreArithmeticNs3170 (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b

def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def Lift (G G' : ℕ → ℕ) : Prop := CoreArithmeticNs3170 G ∧ ∀ b, G^[99] b ≤ G' b

def CoreArithmeticNs78 (i : ℕ) (G G' : ℕ → ℕ) : Prop := CoreArithmeticNs3170 G ∧ ∀ b, jump^[i] G b ≤ G' b

def CoreArithmeticNs3494 (G : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G' : ℕ → ℕ, (∀ b, G b ≤ G' b) → P G'

def Bounded2 (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def PolynomialRingsNs1488 (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, Bounded2 g (q.coeff k)

def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded2 e H ∧ aeval t H = 0

def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

def QuotOfSize (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, Bounded2 g a ∧ Bounded2 g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

def IsMvpolyPolyPropPred238 {ι R F : Type} [Fintype ι] [CommRing R] [Field F] [Algebra R F] (T : Finset ι) (ρ : ι → MvPolynomial ι R)
    (x : ι → F) : Prop :=
  (∀ i ∉ T, aeval x (ρ i) = 0) ∧ ∀ v : ι → F, (∀ l ∈ T, v l = 0) →
    (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0

def Specialises {τ K F : Type} [CommRing K] [CommRing F] (w : τ → K) (w' : τ → F) : Prop :=
  ∀ f : MvPolynomial τ ℤ, aeval w f = 0 → aeval w' f = 0

def IsPolynomialRingsLePred138 : Prop := ∀ G, CoreArithmeticNs3170 G → (∀ b, b < G b) ∧ (∀ i, CoreArithmeticNs3170 G^[i + 1]) ∧ CoreArithmeticNs3170 (jump G) ∧
  (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
  (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧
    2 ^ x ≤ G^[i + 1] b ∧ x.factorial ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧ (∀ b, 10 ^ 9 ≤ G^[3] b) ∧
  (∀ (b n : ℕ) (x : ℕ → ℕ), n ≤ G^[97] b → x 0 ≤ G^[99] b → (∀ j < n, x (j + 1) ≤ G^[99] (x j)) →
    G^[99] (x n) ≤ jump G b) ∧
  (∀ i j, i < j → Lift G^[99 ^ i] G^[99 ^ j]) ∧ (∀ i ≤ 99, ∀ b, G^[99 ^ i] b ≤ jump G b) ∧
  (∀ i j, CoreArithmeticNs78 i G (jump^[i + j] G)) ∧ ∀ i G', CoreArithmeticNs78 (i + 1) G G' → Lift G G' ∧ CoreArithmeticNs78 i (jump G) G'

def IsComputableEqPred2 : Prop := ∀ G : ℕ → ℕ, Computable G → Computable (jump G)

def CombinatoricsGraphNs518 : Prop := ∀ (σ τ : Type) (g g' : ℕ) (P Q : MvPolynomial σ ℤ),
  (g ≤ g' → Bounded2 g P → Bounded2 g' P) ∧ Bounded2 g (0 : MvPolynomial σ ℤ) ∧ (∀ i : σ, Bounded2 1 (X i : MvPolynomial σ ℤ)) ∧
  (∀ m : ℤ, m.natAbs ≤ 2 ^ g → Bounded2 g (C m : MvPolynomial σ ℤ)) ∧ (Bounded2 g P → Bounded2 g (-P)) ∧
  (Bounded2 g P → Bounded2 g Q → Bounded2 (g + 1) (P + Q)) ∧ (Bounded2 g P → Bounded2 g' Q → Bounded2 (g + g') (P * Q)) ∧
  (Bounded2 g P → ∀ k, Bounded2 (k * g) (P ^ k)) ∧ (Bounded2 g P → ∀ i, Bounded2 (2 * g) (pderiv i P)) ∧
  (Bounded2 g P → ∀ f : σ → τ, Bounded2 g (rename f P)) ∧ (Bounded2 g P → P.support.card ≤ 2 ^ g) ∧
  (Bounded2 g P → ∀ f : σ → MvPolynomial τ ℤ, (∀ i, Bounded2 g' (f i)) → Bounded2 (g + g * g') (aeval f P)) ∧
  (∀ (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, Bounded2 g (f i)) →
    Bounded2 (g + s.card) (∑ i ∈ s, f i) ∧ Bounded2 (s.card * g) (∏ i ∈ s, f i)) ∧
  (∀ [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ)), (∀ i j, Bounded2 g (M i j)) →
    Bounded2 (Fintype.card τ * (g + Fintype.card τ)) M.det) ∧
  (∀ R : MvPolynomial (σ ⊕ τ) ℤ, Bounded2 g R → ∀ a, Bounded2 g ((sumAlgEquiv ℤ σ τ R).coeff a)) ∧
  (∀ R : MvPolynomial (Option σ) ℤ, Bounded2 g R → PolynomialRingsNs1488 g (optionEquivLeft ℤ σ R)) ∧
  ∀ R : MvPolynomial (Option σ) ℤ, PolynomialRingsNs1488 g (optionEquivLeft ℤ σ R) → Bounded2 (2 * g + 1) R

end Arithmetic2.V.EffectiveForm
