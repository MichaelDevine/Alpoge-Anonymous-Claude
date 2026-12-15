import Mathlib

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.CurveReduction
open MvPolynomial

def MatrixLinearNs1270 {σ : Type} (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ) : Prop :=
  ∀ (t : σ → ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖t i‖ ≤ ρ) → ‖aeval t f‖ ≤ B * ρ ^ D
def Indep {σ F : Type} [Field F] (t : σ → F) (Z : ℕ) : Prop :=
  ∀ f : MvPolynomial σ ℤ, MatrixLinearNs1270 f Z (2 ^ Z) → aeval t f = 0 → f = 0

variable {σ L : Type} [Field L]

def IC (s : Set L) : Subring L := (integralClosure (Subring.closure s) L).toSubring
def polynomial_rings_mem_of_mvpoly_poly_lem_112 (T : σ → L) : Subring L := IC (Set.range T)
def mvpolyPolyDef_588 (T : σ → L) : Subring L := IC (Set.range T ∪ Set.range (Rat.cast : ℚ → L))
def mvpolyPolyDef_146 (T : σ → L) : MvPolynomial σ ℤ →+* L := (aeval T : MvPolynomial σ ℤ →ₐ[ℤ] L).toRingHom
open Classical in
def val {F : Type} [Field F] {A : Subring L} (φ : A →+* F) (a : L) : F := if h : a ∈ A then φ ⟨a, h⟩ else 0
def PolynomialRingsNs712 (A : Subring L) (T : σ → L) (a : L) (D : ℕ) (B : ℝ) : Prop :=
  ∀ (φ : A →+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖val φ (T i)‖ ≤ ρ) → ‖val φ a‖ ≤ B * ρ ^ D
def CoreArithmeticNs1650 (T : σ → L) (a : L) (D : ℕ) (B : ℝ) : Prop := a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T ∧ PolynomialRingsNs712 (mvpolyPolyDef_588 T) T a D B
def Over {R : Type} [CommRing R] (j : R →+* L) (π : R) (O : ValuationSubring L) : Prop :=
  ∀ x : R, j x ∈ O ∧ (O.valuation (j x) < 1 ↔ π ∣ x)
def polyDef_4 (δ : Derivation ℤ L L) (Λ : Finset (ℕ × ℕ)) : Module.End ℤ L :=
  Polynomial.aeval (R := ℤ) (A := Module.End ℤ L) δ.toLinearMap
    (∏ p ∈ Λ, (Polynomial.C (p.1 : ℤ) * Polynomial.X - Polynomial.C (p.2 : ℤ)))

variable [CharZero L]

abbrev CoreArithmeticNs98 (T : σ → L) : IntermediateField ℚ L := IntermediateField.adjoin ℚ (Set.range T)
def deg_ne_lem (T : σ → L) (a : L) : ℕ := (minpoly (CoreArithmeticNs98 T) a).natDegree
def abelian_heights_lt_lem_46 (T : σ → L) (a : L) : L := Polynomial.aeval a (Polynomial.derivative (minpoly (CoreArithmeticNs98 T) a))
structure ArtinGaloisNs80 {F : Type} [Field F] {m : ℕ} (S : Fin m → F) (X Z : ℕ) (T : σ → L) (ξ : Fin m → L)
    (ev : mvpolyPolyDef_588 T →+* F) (N : ℕ) : Prop where
  basis : IsTranscendenceBasis ℚ T
  pos : 0 < N
  le : N ≤ 2 ^ X
  hs : ∀ i, CoreArithmeticNs1650 T (N * ξ i) X (2 ^ X)
  mvpoly_poly_eq_lem_994 : ∀ i, val ev (ξ i) = S i
  poly : ∀ j, ∃ G : MvPolynomial (Fin m) ℤ, MatrixLinearNs1270 G X (2 ^ X) ∧ aeval ξ G = T j
  rank : Module.finrank (CoreArithmeticNs98 T) (IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range ξ)) ≤ X
  indep : Indep (fun j => val ev (T j)) Z
def CoreArithmeticNs82 (T : σ → L) (MatrixLinearNs770 : IntermediateField (CoreArithmeticNs98 T) L) (w : L) : Prop :=
  ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → (∀ q : ℚ, (q : L) ∈ O) → O.valuation w = 1 →
    ∀ ι ι' : MatrixLinearNs770 →ₐ[CoreArithmeticNs98 T] L, ι ≠ ι' → ∃ b : MatrixLinearNs770, (b : L) ∈ mvpolyPolyDef_588 T ∧ O.valuation (ι b - ι' b) = 1
def IsSaturated {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra K L] (O : ValuationSubring L)
    (B : Finset (E →ₐ[K] L)) : Prop :=
  ∀ ι ∈ B, ∀ ι' : E →ₐ[K] L, (∀ a : E, ι a ∈ O ↔ ι' a ∈ O) → ι' ∈ B

end MatrixLinearNs2372.CurveReduction
