import Proofs.ArtinGalois.MatrixLinearNs1842ArtinGaloisNs1188
import Proofs.MatrixLinear.OptimalSubvarietiesEuclideanPlaneR2
import Proofs.ComplexAnalytic.MatrixLinearNs1428AnalyticExpNorm
import Proofs.ArtinGalois.ComplexAnalyticNs108PrimeLt

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z
open Matrix MvPolynomial Filter Topology Metric
open MatrixLinearNs2372.F (AlgebraicNumbers IsMvpolyPolyIdealEqZeroPred2)
open OptimalSubvarieties (Over ArtinGaloisNs3122)
open OptimalSubvarieties.MatrixLinearNs1842 (ArtinGaloisNs1188 absDef_560)
variable {s : ℕ} {κ : Type}

abbrev LinearRecurrenceNs138 (s : ℕ) := Fin s → ℂ
def abs_lt_lem_58 (A : LinearRecurrenceNs138 s → Fin s → LinearRecurrenceNs138 s) : List (Fin s) → (LinearRecurrenceNs138 s → ℂ) → LinearRecurrenceNs138 s → ℂ
  | [], f => f
  | a :: l, f => fun p => fderiv ℂ (abs_lt_lem_58 A l f) p (A p a)
def MatrixLinearNs84 (A : LinearRecurrenceNs138 s → Fin s → LinearRecurrenceNs138 s) (i : ℕ) (f : LinearRecurrenceNs138 s → ℂ) (p : LinearRecurrenceNs138 s) (x : ℝ) : Prop := ∀ l : List (Fin s), l.length ≤ i → ‖abs_lt_lem_58 A l f p‖ ≤ x
abbrev MatrixLinearNs36 (s i : ℕ) := {ν : Fin s → Fin (i + 1) // ∑ a, (ν a : ℕ) ≤ i}
def abs_sum_exists_of_deg_lem {i : ℕ} (ν : MatrixLinearNs36 s i) : List (Fin s) := (List.finRange s).flatMap fun a => List.replicate (ν.1 a) a
def deriv_dvd_lem {i : ℕ} (A : LinearRecurrenceNs138 s → Fin s → LinearRecurrenceNs138 s) (f : MatrixLinearNs36 s i → LinearRecurrenceNs138 s → ℂ) (p : LinearRecurrenceNs138 s) : ℂ := (of fun ν μ => abs_lt_lem_58 A (abs_sum_exists_of_deg_lem ν) (f μ) p).det
def submodule_eq_lem_354 (s : ℕ) : LinearRecurrenceNs138 s → Fin s → LinearRecurrenceNs138 s := fun _ a => Pi.single a 1
abbrev IsArtinGaloisLtPred22 (η : κ → ℂ) : Set (κ → ℂ) := zeroLocus ℂ (IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η)
def PolynomialRingsNs852 (η : κ → ℂ) (I : Fin s → κ) : Prop :=
  AlgebraicIndependent ℚ (η ∘ I) ∧ ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range (η ∘ I))) (η j)
variable [Fintype κ]
def CoreArithmeticStepNs2 (η : κ → ℂ) (I : Fin s → κ) (β : LinearRecurrenceNs138 s → κ → ℂ) (w : LinearRecurrenceNs138 s) : Prop :=
  AnalyticAt ℂ β w ∧ ∀ᶠ w' in 𝓝 w, β w' ∈ IsArtinGaloisLtPred22 η ∧ β w' ∘ I = w'
def IsMvpolyPolyDetExistsPred4 {ι : Type} (η : κ → ℂ) (I : Fin s → κ) (J : ι → κ) : Prop :=
  ∃ (h : MvPolynomial κ ℂ) (Ξ : (LinearRecurrenceNs138 s → κ → ℂ) → LinearRecurrenceNs138 s → ℂ) (m i e : ℕ) (C : ℝ), eval η h ≠ 0 ∧
    (∀ β w, CoreArithmeticStepNs2 η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → MatrixLinearNs84 A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e) ∧
    ∀ β, CoreArithmeticStepNs2 η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0

def IsDerivInjExistsPred : Prop := ∀ s i, ∃ m : ℕ, ∀ (A : LinearRecurrenceNs138 s → Fin s → LinearRecurrenceNs138 s) (h : LinearRecurrenceNs138 s → ℂ) (f : MatrixLinearNs36 s i → LinearRecurrenceNs138 s → ℂ) p, AnalyticAt ℂ A p →
  AnalyticAt ℂ h p → (∀ μ, AnalyticAt ℂ (f μ) p) →
    deriv_dvd_lem A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (MatrixLinearNs36 s i) * deriv_dvd_lem (submodule_eq_lem_354 s) f p
def IsAnalyticDetDerivExistsPred : Prop := ∀ i N, ∃ c : ℕ, ∀ s (A : LinearRecurrenceNs138 s → Fin s → LinearRecurrenceNs138 s) p (z : LinearRecurrenceNs138 s → LinearRecurrenceNs138 N) (r B x : ℝ), AnalyticAt ℂ A p →
  AnalyticAt ℂ z p → 0 < r → r ≤ 1 → 1 ≤ B → 1 ≤ x →
  (∀ F : LinearRecurrenceNs138 N → ℂ, AnalyticOnNhd ℂ F (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖F v‖ ≤ B) →
    (∀ j, MatrixLinearNs84 A i (fun w => z w j - z p j) p x) → MatrixLinearNs84 A i (fun w => F (z w)) p ((2 * B * x / r) ^ c)) ∧
  ∀ U : LinearRecurrenceNs138 N → LinearRecurrenceNs138 N, AnalyticOnNhd ℂ U (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖U v‖ ≤ B) → r ≤ ‖(fderiv ℂ U (z p)).det‖ →
    (∀ j, MatrixLinearNs84 A i (fun w => U (z w) j) p x) → ∀ j, MatrixLinearNs84 A i (fun w => z w j - z p j) p ((2 * B * x / r) ^ c)
def IsMatrixLinearExistsPred20 : Prop := ∀ s N ρ (e : Fin ρ → LinearRecurrenceNs138 s → ℂ) (z : LinearRecurrenceNs138 s → LinearRecurrenceNs138 N) p, (∀ a, AnalyticAt ℂ (e a) p) → AnalyticAt ℂ z p →
  Function.Injective (fderiv ℂ z p) → (∀ c : Fin ρ → ℂ, (∀ᶠ w in 𝓝 p, ∑ a, c a * e a w = 0) → c = 0) →
  ∃ (i ρ' : ℕ) (σ : MatrixLinearNs36 s i ≃ Fin ρ ⊕ Fin ρ') (P : Fin ρ' → MvPolynomial (Fin N) ℂ),
    deriv_dvd_lem (submodule_eq_lem_354 s) (fun μ => Sum.elim e (fun b w => eval (z w) (P b)) (σ μ)) p ≠ 0
def IsMatrixEventuallyPred2 : Prop := ∀ s (κ : Type) [Fintype κ] (η : κ → ℂ) (I : Fin s → κ), PolynomialRingsNs852 η I → ∃ h, eval η h ≠ 0 ∧
  ∀ y ∈ IsArtinGaloisLtPred22 η, eval y h ≠ 0 → ∃ β, CoreArithmeticStepNs2 η I β (y ∘ I) ∧ (∀ᶠ y' in 𝓝 y, y' ∈ IsArtinGaloisLtPred22 η → y' = β (y' ∘ I)) ∧
    ∀ P, (∀ᶠ w in 𝓝 (y ∘ I), eval (β w) P = 0) → P ∈ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η
def MvpolyPolyIdealStruct98 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) h (f : (κ → ℂ) → ℂ) (N : ℕ) (C : ℝ), P.IsPrime →
  h ∉ P → (∀ y ∈ zeroLocus ℂ P, eval y h ≠ 0 → ‖f y‖ ≤ C * (1 + ‖y‖) ^ N ∧
    ∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ zeroLocus ℂ P → f y' = F y') →
  ∃ a b, b ∉ P ∧ ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 → eval y h ≠ 0 ∧ f y = eval y a / eval y b
def MvpolyPolyStruct118 : Prop := ∀ (κ : Type) [Fintype κ], (∀ (P : Ideal (MvPolynomial κ ℂ)) h, P.IsPrime → h ∉ P →
    zeroLocus ℂ P ⊆ closure {y ∈ zeroLocus ℂ P | eval y h ≠ 0}) ∧ ∀ E : Set (κ → ℂ), IsClosed E →
  (∀ e ∈ E, ∃ h, eval e h ≠ 0 ∧ ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ E), eval z h ≠ 0 → z ∈ E) →
    zeroLocus ℂ (vanishingIdeal ℂ E) ⊆ E
def ComplexAnalyticStruct6 : Prop := ∀ (κ : Type) [Fintype κ] (η : κ → ℂ) P,
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ AlgebraicNumbers, σ a = a) → eval (fun j => σ (η j)) P = 0) → P ∈ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η
def MvpolyPolyIdealStruct154 : Prop := ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (E : Set (κ → ℂ)) (f : ι → MvPolynomial κ ℤ),
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ AlgebraicNumbers, σ a = a) → ∀ e ∈ E, (fun j => σ (e j)) ∈ E) →
  (∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ E), ∃ i, aeval z (f i) ≠ 0) → ∃ N : ℕ, 0 < N ∧ ∀ O : ValuationSubring ℂ,
    O.valuation (N : ℂ) = 1 → ∀ e ∈ E, (∀ j, e j ∈ O) → ∃ i, O.valuation (aeval e (f i)) = 1
def IsDiscrPrimeValExistsPred2 : Prop := ∀ (k : OptimalSubvarieties.MatrixLinearNs1842.AlgClosureLoc10) [NumberField k] (p : ℕ) (O : ValuationSubring ℂ) σ, p.Prime → O.valuation (p : ℂ) < 1 →
  MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1728 O σ → (∃ a ∈ k, σ a ≠ a) → (p : ℤ) ∣ NumberField.discr k
def MvpolyPolyIdealStruct8 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) a b (R : Set κ), P.IsPrime → b ∉ P →
  (∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 → (∀ j ∈ R, ‖y j‖ ≤ B) → ‖eval y a / eval y b‖ ≤ C) →
  ∃ Q : Polynomial (MvPolynomial R ℂ), Q.Monic ∧ ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 →
    Q.eval₂ (eval fun j : R => y j) (eval y a / eval y b) = 0
def IsTotDegExistsPred4 : Prop := ∀ (κ τ : Type) [Fintype κ] [Fintype τ] (η : κ → ℂ) a b (g : τ → MvPolynomial κ ℚ) (R : τ → Set κ),
  a ∉ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η → b ∉ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η → (∀ t, ∃ Q : Polynomial (MvPolynomial (R t) ℂ), Q.Monic ∧ ∀ y ∈ IsArtinGaloisLtPred22 η, eval y b ≠ 0 →
    Q.eval₂ (eval fun j : R t => y j) (eval y a * aeval y (g t) / eval y b) = 0) →
  ∃ x ∈ Subfield.closure (Set.range η), x ≠ 0 ∧ ∃ r, 0 < r ∧ ∀ t, IsIntegral (Algebra.adjoin ℚ (η '' R t)) (x * aeval η (g t) ^ r)
def IsComplexAnalyticEventuallyPred10 : Prop := ∀ (S : ArtinGaloisNs1188) s (κ ι : Type) [Fintype κ] [Fintype ι] (ξ : κ → ∀ m, S.k m) (η : κ → ℂ) (I : Fin s → κ)
  (J : ι → κ), (∀ a, S.artinGaloisDef_1108 (ξ (I a)) ∈ S.CoreArithmeticNs16) → ArtinGaloisNs3122 AlgebraicNumbers S.𝒰 (fun m j => (ξ j m : ℂ)) η → PolynomialRingsNs852 η I → (∃ c, η (J c) = 1) → IsMvpolyPolyDetExistsPred4 η I J →
    ∀ ε > 0, ∀ᶠ m in (S.𝒰 : Filter ℕ), absDef_560 (fun c => (ξ (J c) m : ℂ)) ≤ ε * S.h m
def IsComplexAnalyticEqPred124 : Prop := OptimalSubvarieties.MatrixLinearNs1842.IsArtinGaloisMemPred42 → OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs994 → OptimalSubvarieties.MatrixLinearNs1842.CardStruct → MatrixLinearNs2372.F.PolynomialRingsNs244 → IsMatrixEventuallyPred2 → MvpolyPolyIdealStruct98 → MvpolyPolyIdealStruct8 → IsTotDegExistsPred4 → IsComplexAnalyticEventuallyPred10
def NormSumStruct4 : Prop := ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (f : ι → (κ → ℂ) → ℂ) (h : (κ → ℂ) → ℂ) p,
  (∀ i, AnalyticAt ℂ (f i) p) → AnalyticAt ℂ h p → (∀ᶠ x in 𝓝 p, (∀ i, f i x = 0) → h x = 0) →
    ∃ (N : ℕ) (C : ℝ), ∀ᶠ x in 𝓝 p, ‖h x‖ ^ N ≤ C * ∑ i, ‖f i x‖

end PureShimura.Z
