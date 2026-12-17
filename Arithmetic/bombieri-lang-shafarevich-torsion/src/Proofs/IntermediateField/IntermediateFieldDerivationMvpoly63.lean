import Mathlib

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_3096
open MvPolynomial

def aux_sym_4958 {σ : Type} (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ) : Prop :=
  ∀ (t : σ → ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖t i‖ ≤ ρ) → ‖aeval t f‖ ≤ B * ρ ^ D
def Indep {σ F : Type} [Field F] (t : σ → F) (Z : ℕ) : Prop :=
  ∀ f : MvPolynomial σ ℤ, aux_sym_4958 f Z (2 ^ Z) → aeval t f = 0 → f = 0

variable {σ L : Type} [Field L]

def IC (s : Set L) : Subring L := (integralClosure (Subring.closure s) L).toSubring
def aux_decl_700 (T : σ → L) : Subring L := IC (Set.range T)
def aux_sym_4464 (T : σ → L) : Subring L := IC (Set.range T ∪ Set.range (Rat.cast : ℚ → L))
def aux_sym_1037 (T : σ → L) : MvPolynomial σ ℤ →+* L := (aeval T : MvPolynomial σ ℤ →ₐ[ℤ] L).toRingHom
open Classical in
def val {F : Type} [Field F] {A : Subring L} (φ : A →+* F) (a : L) : F := if h : a ∈ A then φ ⟨a, h⟩ else 0
def AuxStruct114 (A : Subring L) (T : σ → L) (a : L) (D : ℕ) (B : ℝ) : Prop :=
  ∀ (φ : A →+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖val φ (T i)‖ ≤ ρ) → ‖val φ a‖ ≤ B * ρ ^ D
def aux_sym_4240 (T : σ → L) (a : L) (D : ℕ) (B : ℝ) : Prop := a ∈ aux_decl_700 T ∧ AuxStruct114 (aux_sym_4464 T) T a D B
def Over {R : Type} [CommRing R] (j : R →+* L) (π : R) (O : ValuationSubring L) : Prop :=
  ∀ x : R, j x ∈ O ∧ (O.valuation (j x) < 1 ↔ π ∣ x)
def aux_sym_687 (δ : Derivation ℤ L L) (Λ : Finset (ℕ × ℕ)) : Module.End ℤ L :=
  Polynomial.aeval (R := ℤ) (A := Module.End ℤ L) δ.toLinearMap
    (∏ p ∈ Λ, (Polynomial.C (p.1 : ℤ) * Polynomial.X - Polynomial.C (p.2 : ℤ)))

variable [CharZero L]

abbrev AuxNs187 (T : σ → L) : IntermediateField ℚ L := IntermediateField.adjoin ℚ (Set.range T)
def aux_sym_377 (T : σ → L) (a : L) : ℕ := (minpoly (AuxNs187 T) a).natDegree
def aux_sym_3635 (T : σ → L) (a : L) : L := Polynomial.aeval a (Polynomial.derivative (minpoly (AuxNs187 T) a))
structure AuxNs400 {F : Type} [Field F] {m : ℕ} (S : Fin m → F) (X Z : ℕ) (T : σ → L) (ξ : Fin m → L)
    (ev : aux_sym_4464 T →+* F) (N : ℕ) : Prop where
  basis : IsTranscendenceBasis ℚ T
  pos : 0 < N
  le : N ≤ 2 ^ X
  hs : ∀ i, aux_sym_4240 T (N * ξ i) X (2 ^ X)
  aux_sym_4299 : ∀ i, val ev (ξ i) = S i
  poly : ∀ j, ∃ G : MvPolynomial (Fin m) ℤ, aux_sym_4958 G X (2 ^ X) ∧ aeval ξ G = T j
  rank : Module.finrank (AuxNs187 T) (IntermediateField.adjoin (AuxNs187 T) (Set.range ξ)) ≤ X
  indep : Indep (fun j => val ev (T j)) Z
def AuxNs163 (T : σ → L) (aux_sym_2706 : IntermediateField (AuxNs187 T) L) (w : L) : Prop :=
  ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → (∀ q : ℚ, (q : L) ∈ O) → O.valuation w = 1 →
    ∀ ι ι' : aux_sym_2706 →ₐ[AuxNs187 T] L, ι ≠ ι' → ∃ b : aux_sym_2706, (b : L) ∈ aux_sym_4464 T ∧ O.valuation (ι b - ι' b) = 1
def aux_sym_305 {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra K L] (O : ValuationSubring L)
    (B : Finset (E →ₐ[K] L)) : Prop :=
  ∀ ι ∈ B, ∀ ι' : E →ₐ[K] L, (∀ a : E, ι a ∈ O ↔ ι' a ∈ O) → ι' ∈ B

end aux_sym_9078.aux_sym_3096
