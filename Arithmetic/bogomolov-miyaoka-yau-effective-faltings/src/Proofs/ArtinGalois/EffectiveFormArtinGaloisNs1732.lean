import Proofs.ArtinGalois.EffectiveFormArtinGaloisExists
import Proofs.ArtinGalois.CoreArithmeticNs3662ArtinGalois748

noncomputable section

namespace Arithmetic2.EffectiveForm

open MvPolynomial CoreArithmeticNs3662

structure ArtinGaloisNs1732 : Type 1 where
  K : Type
  [field : Field K]
  [alg : Algebra ℂ K]
  [polynomial_rings_mem_of_has_deriv_deriv_lem : MatrixLinearNs232 ℂ K]
  z : Fin 2 → K
  top : IntermediateField.adjoin ℂ (Set.range z) = ⊤

attribute [instance] ArtinGaloisNs1732.field ArtinGaloisNs1732.alg ArtinGaloisNs1732.polynomial_rings_mem_of_has_deriv_deriv_lem

def mvpolyPolyDef_1002 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (f : K) : ℕ := (core_arithmetic_eq_lem_300 k f).artinGaloisDef_748.toNat

def matrix_linear_eq_of_mvpoly_poly_lem_274 (D : ℕ) (y : ℕ × ℕ → ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1), C (y m) * X 0 ^ m.1 * X 1 ^ m.2

namespace ArtinGaloisNs1732
variable (C : ArtinGaloisNs1732)

def PolynomialRingsLemmasNs (n : ℕ) : Prop := ∃ G : MvPolynomial (Fin 2) ℂ, G ≠ 0 ∧ G.totalDegree ≤ n ∧ aeval C.z G = 0

def ArtinGaloisNs2186 (a : Fin 2 → ℂ) : Prop := ∀ p : MvPolynomial (Fin 2) ℂ, aeval C.z p = 0 → eval a p = 0

def linearRecurrenceDef (D : ℕ) (y : Bool × ℕ × ℕ → ℂ) : C.K := aeval C.z (matrix_linear_eq_of_mvpoly_poly_lem_274 D fun m => y (true, m)) / aeval C.z (matrix_linear_eq_of_mvpoly_poly_lem_274 D fun m => y (false, m))

end ArtinGaloisNs1732

variable (Γ : ComplexAnalyticNs64) (C : ∀ π, Γ.X π → ArtinGaloisNs1732)

def ConvexMeasureNs1422 : Prop := (∃ n : Γ.P → ℕ, ArtinGaloisNs2378 n ∧ ∀ π x, (C π x).PolynomialRingsLemmasNs (n π)) ∧
  PolynomialRingsNs30 (Γ.abelian_heights_le_lem_14 fun _ => Fin 2) fun π x => (C π x.1).ArtinGaloisNs2186 x.2

def ArtinGaloisNs1644 (φ : ∀ π x, (C π x).K) : Prop := (∃ e : Γ.P → ℕ, ArtinGaloisNs2378 e ∧ ∀ π x, mvpolyPolyDef_1002 ℂ (φ π x) ≤ e π) ∧
  PolynomialRingsNs30 (Γ.polynomial_rings_eq_of_mvpoly_poly_lem_4.abelian_heights_le_lem_14 fun _ => Bool × ℕ × ℕ) fun p x => φ p.1 x.1 = (C p.1 x.1).linearRecurrenceDef p.2 x.2

def ArtinGaloisNs1704 (Q : ∀ π x, Place ℂ (C π x).K) : Prop :=
  PolynomialRingsNs30 (Γ.polynomial_rings_eq_of_mvpoly_poly_lem_4.abelian_heights_le_lem_14 fun _ => Bool × ℕ × ℕ) fun p x => (Q p.1 x.1).suppSumProdDef 1 ((C p.1 x.1).linearRecurrenceDef p.2 x.2)

def ArtinGaloisNs2468 (W : Γ.P → Type) (φ : ∀ π x, W π → (C π x).K) : Prop :=
  ArtinGaloisNs1644 (Γ.IsArtinGaloisLtPred2 W) (fun p x => C p.1 x) fun p x => φ p.1 x p.2

def ArtinGaloisNs3060 (W : Γ.P → Type) (Q : ∀ π x, W π → Place ℂ (C π x).K) : Prop :=
  ArtinGaloisNs1704 (Γ.IsArtinGaloisLtPred2 W) (fun p x => C p.1 x) fun p x => Q p.1 x p.2

variable {Γ} {Γ' : ComplexAnalyticNs64}

abbrev Hom.sumDef_12 (ρ : Hom Γ' Γ) (C : ∀ π, Γ.X π → ArtinGaloisNs1732) : ∀ π, Γ'.X π → ArtinGaloisNs1732 := fun π x => C (ρ.par π) (ρ.pt x)

variable {C}

theorem ConvexMeasureNs1422.pull (h : ConvexMeasureNs1422 Γ C) (ρ : Hom Γ' Γ) : ConvexMeasureNs1422 Γ' (ρ.sumDef_12 C) :=
  let ⟨⟨_, t, d⟩, h⟩ := h; ⟨⟨_, t.comp ρ.core_arithmetic_prop_of_prime_lem_8, fun _ _ => d _ _⟩, h.pull (ρ.abelian_heights_le_lem_14 _)⟩

theorem ArtinGaloisNs1644.pull {φ} (h : ArtinGaloisNs1644 Γ C φ) (ρ : Hom Γ' Γ) : ArtinGaloisNs1644 Γ' (ρ.sumDef_12 C) fun π x => φ (ρ.par π) (ρ.pt x) :=
  let ⟨⟨_, t, d⟩, h⟩ := h; ⟨⟨_, t.comp ρ.core_arithmetic_prop_of_prime_lem_8, fun _ _ => d _ _⟩, h.pull (ρ.polynomial_rings_eq_of_mvpoly_poly_lem_4.abelian_heights_le_lem_14 _)⟩

theorem ArtinGaloisNs1704.pull {Q} (h : ArtinGaloisNs1704 Γ C Q) (ρ : Hom Γ' Γ) : ArtinGaloisNs1704 Γ' (ρ.sumDef_12 C) fun π x => Q (ρ.par π) (ρ.pt x) :=
  PolynomialRingsNs30.pull h (ρ.polynomial_rings_eq_of_mvpoly_poly_lem_4.abelian_heights_le_lem_14 _)

theorem ArtinGaloisNs1644.congr {φ ψ} (h : ArtinGaloisNs1644 Γ C φ) (e : ∀ π x, ψ π x = φ π x) : ArtinGaloisNs1644 Γ C ψ := by
  rwa [show ψ = φ from funext fun π => funext fun x => e π x]

theorem ArtinGaloisNs2468.pull {W φ} (h : ArtinGaloisNs2468 Γ C W φ) (ρ : Hom Γ' Γ) :
    ArtinGaloisNs2468 Γ' (ρ.sumDef_12 C) (fun π => W (ρ.par π)) fun π x => φ (ρ.par π) (ρ.pt x) := ArtinGaloisNs1644.pull h (ρ.IsArtinGaloisLtPred2 W)

theorem ArtinGaloisNs3060.pull {W Q} (h : ArtinGaloisNs3060 Γ C W Q) (ρ : Hom Γ' Γ) :
    ArtinGaloisNs3060 Γ' (ρ.sumDef_12 C) (fun π => W (ρ.par π)) fun π x => Q (ρ.par π) (ρ.pt x) := ArtinGaloisNs1704.pull h (ρ.IsArtinGaloisLtPred2 W)

theorem ArtinGaloisNs2468.core_arithmetic_exists_lem_24 {W φ} (h : ArtinGaloisNs2468 Γ C W φ) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    ArtinGaloisNs1644 Γ' (ρ.sumDef_12 C) fun π x => φ (ρ.par π) (ρ.pt x) (j π) := ArtinGaloisNs1644.pull h (ρ.toCoreArithmeticNs30 j)

theorem ArtinGaloisNs3060.core_arithmetic_exists_lem_24 {W Q} (h : ArtinGaloisNs3060 Γ C W Q) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    ArtinGaloisNs1704 Γ' (ρ.sumDef_12 C) fun π x => Q (ρ.par π) (ρ.pt x) (j π) := ArtinGaloisNs1704.pull h (ρ.toCoreArithmeticNs30 j)

theorem ArtinGaloisNs2468.intro {W : Γ.P → Type} {φ : ∀ π x, W π → (C π x).K} (h : ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), ArtinGaloisNs1644 Γ' (ρ.sumDef_12 C) fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : ArtinGaloisNs2468 Γ C W φ :=
  h _ (.polynomialRingsDef_38 Γ W) fun p => p.2

theorem ArtinGaloisNs3060.intro {W : Γ.P → Type} {Q : ∀ π x, W π → Place ℂ (C π x).K} (h : ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), ArtinGaloisNs1704 Γ' (ρ.sumDef_12 C) fun π x => Q (ρ.par π) (ρ.pt x) (j π)) : ArtinGaloisNs3060 Γ C W Q :=
  h _ (.polynomialRingsDef_38 Γ W) fun p => p.2

end Arithmetic2.EffectiveForm
