import Proofs.WittSubspace.WittSubspaceNs878MvpolyPolyDeriv
import Proofs.CoreArithmetic.CoreArithmeticNs3170WittSubspaceLe
import Proofs.WittSubspace.TensorLiouvilleTellNsTowerConstants

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188
open NumberField MvPolynomial TrivSqZeroExt Arithmetic2.V.EffectiveForm
open Fintype (card)

def coeffDef_2 {d : ℕ} {A : Type} [CommRing A] (z : Fin d → A) (i : Fin d) : A :=
  (∏ a, (Polynomial.X - Polynomial.C (z a))).coeff i

def polyCoeffSumDef {d : ℕ} {A : Type} [CommRing A] (z β : Fin d → A) (i : Fin d) : A :=
  (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (z a))).coeff i

def det_sum_exists_lem {ι A : Type} [CommRing A] (y v : ι → A) (i : ι) : DualNumber A := inl (y i) + inr (v i)

structure ArtinGaloisNs2378 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (B : ℕ) (θ : ℝ) : Prop where
  pos : 0 < θ
  le_one : θ ≤ 1
  sum : ∀ (ι : Type) (s : Finset ι) (a : ι → F) (x : ℝ), s.card ≤ B → 0 ≤ x → (∀ i ∈ s, w (a i) ≤ x) →
    θ * w (∑ i ∈ s, a i) ≤ x
  nat : ∀ n : ℕ, 0 < n → n ≤ B → θ ≤ w n

def CoreArithmeticNs1838 : Prop := ∀ B : ℕ, 0 < B → ArtinGaloisNs2378 (NormedField.toAbsoluteValue ℂ) B (1 / B) ∧
  ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ), IsNonarchimedean w → ArtinGaloisNs2378 w B (w B.factorial)

def IsMvpolyPolyProdExistsPred8 : Prop := ∀ (g d : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Option τ) ℤ), Bounded2 g H →
  ∃ R : MvPolynomial τ ℤ, Bounded2 ((2 * (d + g) + 1) ^ 2) R ∧ ∀ (A : Type) [CommRing A] (z : Fin d → A) (y : τ → A),
    y ∘ u = coeffDef_2 z → aeval y R = ∏ a, aeval (fun o : Option τ => o.elim (z a) y) H

def PolynomialRingsNs200 : Prop := ∀ (A : Type) [CommRing A],
  (∀ (ι : Type) [Fintype ι] (y v : ι → A) (f : MvPolynomial ι ℤ),
    aeval (det_sum_exists_lem y v) f = inl (aeval y f) + inr (mvpolyPolyDerivDef_50 y v f)) ∧
  ∀ (d : ℕ) (z β : Fin d → A), coeffDef_2 (det_sum_exists_lem z β) = det_sum_exists_lem (coeffDef_2 z) (polyCoeffSumDef z β)

def PolynomialRingsNs942 : Prop := ∀ (F S σ : Type) [Field F] [Fintype S] [DecidableEq S] [Fintype σ] (w : AbsoluteValue F ℝ)
  (B : ℕ) (θ Λ : ℝ) (a b : S → σ → F) (T : σ → F) (M : S → ℝ) (s₀ : S), ArtinGaloisNs2378 w B θ → card σ ^ card S ≤ B → 0 ≤ Λ →
  (∀ s, 0 ≤ M s) → (∀ α, w ((∏ s, ∑ p, C (det_sum_exists_lem (a s) (b s) p) * X p).coeff α).snd ≤
    Λ * w ((∏ s, ∑ p, C (det_sum_exists_lem (a s) (b s) p) * X p).coeff α).fst) →
  (∀ s p, w (a s p * T p) ≤ M s) → ∑ p, a s₀ p * T p = 0 →
    θ ^ 2 * (w (∑ p, b s₀ p * T p) * ∏ s ∈ Finset.univ.erase s₀, w (∑ p, a s p * T p)) ≤ Λ * ∏ s, M s

def CombinatoricsGraphNs22 : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (B d : ℕ) (θ : ℝ) (z : Fin d → F)
  (s : Fin d → Fin d), ArtinGaloisNs2378 w B θ → d.factorial + 2 ≤ B → Function.Injective z → s ≠ id →
    ∃ a b, θ ^ (d.factorial + 3) ≤ w ((z a - z b)⁻¹ * (z (s a) - z (s b) - (z a - z b)))

def CombinatoricsGraphNs656 : Prop := ∀ (F S P : Type) [Field F] [Fintype S] [Fintype P] (w : AbsoluteValue F ℝ) (B : ℕ) (θ : ℝ)
  (c : S → P → F), ArtinGaloisNs2378 w B θ → card S + 2 ≤ B →
    ∃ t : P → ℕ, (∀ p, t p ≤ card S ^ 2) ∧ ∀ s p, θ ^ (3 * card S) * w (c s p) ≤ w (∑ r, t r * c s r)

def CombinatoricsGraphNs1054 : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (d : ℕ) (q : ℝ) (z β : Fin d → F),
  IsNonarchimedean w → 1 < q → (∀ n : ℕ, 0 < n → n ≤ d → w n = 1) → (∀ a, w (z a) ≤ 1) →
  (∀ i, w (polyCoeffSumDef z β i) ≤ 1) → (∀ a b, w (β a - β b) ≤ q * w (z a - z b)) → ∀ a, w (β a) < q

def MatrixLinearNs1924 : Prop := ∀ (d : ℕ) (P : Polynomial ℚ) (v : Fin d → ℚ), P.Separable → ∃ R : Polynomial ℚ,
  ∀ (F : Type) [Field F] [CharZero F] (z : Fin d → F),
    P.map (algebraMap ℚ F) = ∏ a, (Polynomial.X - Polynomial.C (z a)) →
      (polyCoeffSumDef z fun a => Polynomial.aeval (z a) R) = fun i => (v i : F)

def IsPolyInjNatDegExistsPred : Prop := ∀ (x : ℂ) (d : ℕ), IsIntegral ℚ x → (minpoly ℚ x).natDegree = d →
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : F →+* ℂ) (z : Fin d → F), Function.Injective z ∧
    (minpoly ℚ x).map (algebraMap ℚ F) = ∏ a, (Polynomial.X - Polynomial.C (z a))

variable (G : ℕ → ℕ)

def IsMvpolyPolyProdExistsPred10 : Prop := ∀ (g d k : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Fin k ⊕ τ) ℤ), d + k ≤ g →
  Bounded2 g H → ∃ R : MvPolynomial τ ℤ, Bounded2 (G g) R ∧ ∀ (A : Type) [CommRing A] (z : Fin d → A) (y : τ → A),
    y ∘ u = coeffDef_2 z → aeval y R = ∏ s : Fin k → Fin d, aeval (Sum.elim (z ∘ s) y) H

def IsMvpolyPolyCoeffExistsPred4 : Prop := ∀ (g d : ℕ) (σ : Type) [Fintype σ] (x : σ → MvPolynomial (Fin d) ℤ), d + card σ ≤ g →
  (∀ p, Bounded2 g (x p)) → ∃ f : (σ →₀ ℕ) → MvPolynomial (Fin d) ℤ, (∀ α, Bounded2 (G g) (f α)) ∧
    ∀ (A : Type) [CommRing A] (z : Fin d → A) (α : σ →₀ ℕ),
      aeval (coeffDef_2 z) (f α) = (∏ s : Fin d → Fin d, ∑ p, C (aeval (z ∘ s) (x p)) * X p).coeff α

def IsMvpolyPolyInjLePred2 : Prop := ∀ (g d : ℕ) (F : Type) [Field F] (w : AbsoluteValue F ℝ) (θ Λ : ℝ) (z β : Fin d → F)
  (x : MvPolynomial (Fin d) ℤ) (r : F), d ≤ g → Bounded2 g x → ArtinGaloisNs2378 w (G g) θ → Function.Injective z → 0 ≤ Λ →
  (∀ f, Bounded2 (G g) f → w (mvpolyPolyDerivDef_50 (coeffDef_2 z) (polyCoeffSumDef z β) f) ≤ Λ * w (aeval (coeffDef_2 z) f)) →
    w (r * aeval z x) ≤ 1 → θ ^ G g * w (r * mvpolyPolyDerivDef_50 z β x) ≤ Λ

def IsPolyInjLePred : Prop := ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (z : Fin d → F)
  (R : Polynomial ℚ) (e v : Fin d → ℚ) (a : Fin d), d ≤ g → Function.Injective z → (∀ b, IsIntegral ℤ (z b)) →
  ExplicitBounds.ArtinGaloisNs1054.IsPrimeDvdPred28 m (τ (z a)) → (coeffDef_2 z = fun i => (e i : F)) →
  ((polyCoeffSumDef z fun b => Polynomial.aeval (z b) R) = fun i => (v i : F)) →
  (∀ f, Bounded2 (G g) f → IsPadicNormPrimeMvpolyLePred (m * (G g).factorial) e v f) →
    IsIntegral ℤ (((G g).factorial : F) * Polynomial.aeval (z a) R)

def PolynomialRingsNs2304 : Prop := CombinatoricsGraphNs518 → IsMvpolyPolyProdExistsPred8
def PolynomialRingsNs1646 : Prop := CombinatoricsGraphNs518 → IsMvpolyPolyProdExistsPred8 → ∀ G G', CoreArithmeticNs78 1 G G' → IsMvpolyPolyProdExistsPred10 G'
def PolynomialRingsNs1132 : Prop := CombinatoricsGraphNs518 → ∀ G G', Lift G G' → IsMvpolyPolyProdExistsPred10 G → IsMvpolyPolyCoeffExistsPred4 G'
def PolynomialRingsNs1052 : Prop := CombinatoricsGraphNs518 → PolynomialRingsNs200 → PolynomialRingsNs942 → CombinatoricsGraphNs22 → CombinatoricsGraphNs656 → ∀ G G', Lift G G' →
  IsMvpolyPolyCoeffExistsPred4 G → IsMvpolyPolyInjLePred2 G'
def WittSubspaceAlgebraNs : Prop := CombinatoricsGraphNs518 → ExplicitBounds.WittSubspaceNs430.TensorLiouvilleTellNs.WittSubspaceNs912 → ExplicitBounds.ArtinGaloisNs1054.FinPlacePrimeStruct → CoreArithmeticNs1838 → CombinatoricsGraphNs1054 →
  ∀ G G', Lift G G' → IsMvpolyPolyInjLePred2 G → IsPolyInjLePred G'
def WittSubspaceNs662 : Prop := CombinatoricsGraphNs518 → CoreArithmeticNs1838 → MatrixLinearNs1924 → IsPolyInjNatDegExistsPred → ∀ G G', Lift G G' →
  IsMvpolyPolyInjLePred2 G → IsPolyInjLePred G → IsCoeffNatDegLePred12 G'

structure WittSubspaceNs1034 : Prop where
  core_arithmetic_prop_of_prime_lem_8 : CoreArithmeticNs1838
  roots : PolynomialRingsNs2304
  dual : PolynomialRingsNs200
  product : PolynomialRingsNs942
  separation : CombinatoricsGraphNs22
  vector : CombinatoricsGraphNs656
  strict : CombinatoricsGraphNs1054
  polyCoeffSumDef : MatrixLinearNs1924
  split : IsPolyInjNatDegExistsPred
  maps : PolynomialRingsNs1646
  complex_analytic_iff_of_mvpoly_poly_lem_6 : PolynomialRingsNs1132
  speed : PolynomialRingsNs1052
  integral : WittSubspaceAlgebraNs
  core_arithmetic_eq_lem_5498 : WittSubspaceNs662

end Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188
