import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open MvPolynomial

def ContainsSpecialLinear (R : ℕ) : Prop := 65536 ≤ R
def A (k R : ℕ) : ℕ := (ack 6)^[k] R
structure PolynomialRingsNs712 (F : ℕ → ℕ) : Prop where
  mono : Monotone F
  le : ∀ R, A 9 R ≤ F R
def IsCombinatoricsGraphLePred60 (F : ℕ → ℕ) : ℕ → ℕ := F^[99]
def artinGaloisDef (F : ℕ → ℕ) (R : ℕ) : ℕ := F^[F R] R

def PolynomialRingsNs410 {K : Type} [CommRing K] (R : ℕ) (z : K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0
def PolynomialRingsNs8 {σ K : Type} [CommRing K] (R : ℕ) (P : MvPolynomial σ K) : Prop := P.totalDegree ≤ R ∧ ∀ m, PolynomialRingsNs410 R (P.coeff m)

class MatrixLinearNs44 (K α : Type) where
  ι : Type
  [fin : Fintype ι]
  e : α ≃ (ι → K)
attribute [instance] MatrixLinearNs44.fin
instance (K : Type) : MatrixLinearNs44 K K := ⟨Unit, (Equiv.funUnique Unit K).symm⟩
instance : MatrixLinearNs44 ℝ ℂ := ⟨Fin 2, Complex.equivRealProd.trans (finTwoArrowEquiv ℝ).symm⟩
instance (K : Type) : MatrixLinearNs44 K Unit := ⟨Empty, Equiv.ofUnique _ _⟩
instance (K α β : Type) [a : MatrixLinearNs44 K α] [b : MatrixLinearNs44 K β] : MatrixLinearNs44 K (α × β) :=
  ⟨a.ι ⊕ b.ι, (a.e.prodCongr b.e).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm⟩
instance (K σ α : Type) [Fintype σ] [a : MatrixLinearNs44 K α] : MatrixLinearNs44 K (σ → α) :=
  ⟨σ × a.ι, (Equiv.arrowCongr (.refl σ) a.e).trans (Equiv.curry _ _ _).symm⟩
instance (K σ τ α : Type) [Fintype σ] [Fintype τ] [MatrixLinearNs44 K α] : MatrixLinearNs44 K (Matrix σ τ α) := inferInstanceAs (MatrixLinearNs44 K (σ → τ → α))
def diff_deriv_eq_lem (K α : Type) [MatrixLinearNs44 K α] : ℕ := Fintype.card (MatrixLinearNs44.ι K α)

structure CoreArithmeticNs1748 (K : Type) where
  W : Type
  r : W → K → K → Prop
def artinGaloisDef_1422 : CoreArithmeticNs1748 ℂ := ⟨Unit, fun _ x y => x = y⟩
def IsArtinGaloisLePred46 : CoreArithmeticNs1748 ℝ := ⟨Unit, fun _ x y => x ≤ y⟩
def IsMvpolyPolyValNePred : CoreArithmeticNs1748 ℂ := ⟨{O : ValuationSubring ℂ // O ≠ ⊤}, fun O x y => O.1.valuation x ≤ O.1.valuation y⟩

section
variable {K : Type} [Field K] (T : CoreArithmeticNs1748 K) {α β : Type} [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] (R : ℕ)
def ev (a : α) (P : MvPolynomial (MatrixLinearNs44.ι K α) K) : K := eval (MatrixLinearNs44.e a) P
def Eqv (w : T.W) (a : α) (w' : T.W) (a' : α) : Prop :=
  ∀ P Q, PolynomialRingsNs8 R P → PolynomialRingsNs8 R Q → (T.r w (ev a P) (ev a Q) ↔ T.r w' (ev a' P) (ev a' Q))
def IsArtinGaloisEqPred256 (S : T.W → α → Prop) : Prop := ∀ w a w' a', Eqv T R w a w' a' → S w a → S w' a'
variable (K)
def MatrixLinearNs2040 (f : α → β) : Prop := ∀ j, ∃ P, PolynomialRingsNs8 R P ∧ ∀ a, MatrixLinearNs44.e (K := K) (f a) j = ev a P
def IsArtinGaloisEqPred1018 (b : β) : Prop := ∀ j, PolynomialRingsNs410 R (MatrixLinearNs44.e (K := K) b j)
def ArtinGaloisNs2632 (a : α) (b : β) : Prop := ∀ j, ∃ P : MvPolynomial (MatrixLinearNs44.ι K (α × K)) K, PolynomialRingsNs8 R P ∧
  ev (a, MatrixLinearNs44.e (K := K) b j) P = 0 ∧ ∃ t : K, ev (a, t) P ≠ 0
end
abbrev IsArtinGaloisEqPred1512 {α : Type} [MatrixLinearNs44 ℂ α] (R : ℕ) (S : α → Prop) : Prop := IsArtinGaloisEqPred256 artinGaloisDef_1422 R fun _ => S
abbrev MatrixLinearNs1698 {α : Type} [MatrixLinearNs44 ℝ α] (R : ℕ) (S : α → Prop) : Prop := IsArtinGaloisEqPred256 IsArtinGaloisLePred46 R fun _ => S
abbrev IsArtinGaloisEqPred1122 {α : Type} [MatrixLinearNs44 ℂ α] (R : ℕ) (S : ValuationSubring ℂ → α → Prop) : Prop := IsArtinGaloisEqPred256 IsMvpolyPolyValNePred R fun O => S O.1
def Ab (b : ℕ) (P : ℕ → ValuationSubring ℂ → Prop) : Prop :=
  ∀ p : ℕ, p.Prime → b < p → ∀ V : ValuationSubring ℂ, V.valuation p < 1 → P p V
def CoreArithmeticNs1650 {σ : Type} (k : IntermediateField ℚ ℂ) (η : ℝ) (x : σ → ℂ) : Prop := FiniteDimensional ℚ k ∧ 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧
  ∀ i : Option σ, s * i.elim 1 x ∈ k ∧ IsIntegral ℤ (s * i.elim 1 x) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ (s * i.elim 1 x)‖ ≤ Real.exp η

end PureShimuraBounds
