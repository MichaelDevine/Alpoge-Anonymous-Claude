import Proofs.AbelianHeights.TowerConstantsMvpolyPolyPred112
import Proofs.LinearRecurrence.MatrixLinearNs188Coeff2
import Proofs.CoreArithmetic.CountingFieldsBoundsAllCountsWith

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878 MvPolynomial _root_.NumberField _root_.AbcStatement Arithmetic2.V.EffectiveForm
  Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188
open Fintype (card)

def IsMvpolyPolyAbsEqZeroPred16 {σ Φ : Type} [Fintype σ] (ξ : Φ → MvPolynomial σ ℤ) (c M : ℕ) (e : σ → ℚ) : Prop :=
  ∀ v : σ → ℚ,
  (∀ i, c * |mvpolyPolyDerivDef_50 e v (ξ i)| ≤ |aeval e (ξ i)| ∧ IsPadicNormPrimeMvpolyLePred M e v (ξ i)) → v = 0

def IsMvpolyPolyAbsLePred8 {σ Φ : Type} (ξ : Φ → MvPolynomial σ ℤ) (η : ℝ) (e e' : σ → ℚ) : Prop :=
  ∀ i, |((aeval e (ξ i) - aeval e' (ξ i) : ℚ) : ℝ)| ≤ η * |((aeval e (ξ i) : ℚ) : ℝ)|

def mvpolyPolyMvpolyDef_124 (k : ℕ) {σ Φ : Type} (ξ : Φ → MvPolynomial σ ℤ) :
    Option (Fin k) × Φ ⊕ Fin k × Φ → MvPolynomial (Option (Fin k) × σ) ℤ :=
  Sum.elim (fun p => rename (Prod.mk p.1) (ξ p.2))
    fun p => rename (Prod.mk (some p.1)) (ξ p.2) - rename (Prod.mk none) (ξ p.2)

def WittSubspaceNs1166 : Prop := ∀ (c M k ρ : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (η : ℝ)
  (e : Option (Fin k) → σ → ℚ), 0 < c → 0 < ρ → 4 * c * ρ * η ≤ 1 → (∀ j, IsMvpolyPolyAbsEqZeroPred16 ξ c M (e j)) →
  (∀ j, IsMvpolyPolyAbsLePred8 ξ η (e (some j)) (e none)) → ∃ abs_eq_lem_500 : _ → Fin ((8 * c * ρ + 1) ^ card Φ),
    ¬ IsMvpolyPolyPropPred28 (mvpolyPolyMvpolyDef_124 k ξ) (fun l => e l.1 l.2) M ρ abs_eq_lem_500

def PolynomialRingsNs608 : Prop := ∀ (c : ℕ) (σ Φ : Type) [Fintype Φ] (ξ : Φ → MvPolynomial σ ℤ) (L Λ : ℝ),
  (∀ i, Bounded2 c (ξ i)) → 0 ≤ L → 0 ≤ Λ → ∃ (C : ℕ) (cell : (σ → ℤ) → Fin C),
    (C : ℝ) ≤ ((4 * c * (L + 1) + 3) * Real.exp Λ) ^ card Φ ∧ ∀ e e' : σ → ℤ,
      (∀ l, |(e l : ℝ)| ≤ Real.exp L ∧ |(e' l : ℝ)| ≤ Real.exp L) → cell e = cell e' →
        IsMvpolyPolyAbsLePred8 ξ (Real.exp (-Λ)) (fun l => e l) fun l => e' l

def IsMvpolyPolyExpLePred8 : Prop := ∀ (a c M m : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (i : σ)
  (J : ℝ) (e : Option (Fin (40 * a ^ 2)) → σ → ℤ), card σ + card Φ ≤ a →
      (∀ i, Bounded2 (2 ^ a) (ξ i)) →
  c ≤ tower 2 a → 0 < M → (M : ℝ) ≤ Real.exp J → ((m + 2) ^ IsCoreArithmeticLtPred80 (243 * a ^ 3 + 2) : ℕ) ≤ J →
  (∀ j l, |(e j l : ℝ)| ≤ Real.exp (a * J)) → (∀ j, IsMvpolyPolyAbsEqZeroPred16 ξ c M fun l => e j l) →
  (∀ j, IsMvpolyPolyAbsLePred8 ξ (Real.exp (-(J / (4 * a ^ 2)))) (fun l => e (some j) l) fun l => e none l) →
    IsMvpolyPolyLogExistsPred18 m (IsCoreArithmeticLtPred80 (243 * a ^ 3 + 2)) J fun j => (e (some j) i : ℚ)

def IsMvpolyPolyExpLePred10 : Prop := ∀ (a c M : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (J : ℝ)
  (T : Finset (σ → ℤ)), card σ + card Φ ≤ a → (∀ i, Bounded2 (2 ^ a) (ξ i)) → c ≤ tower 2 a → 0 < M →
  (M : ℝ) ≤ Real.exp J → (tower 4 (10 ^ 7 * a ^ 6) : ℕ) ≤ J →
  (∀ e ∈ T, (∀ l, |(e l : ℝ)| ≤ Real.exp (a * J)) ∧ IsMvpolyPolyAbsEqZeroPred16 ξ c M fun l => e l) → (T.card : ℝ) ≤
      Real.exp (J / a)

def mvpolyPolyDef_958 (g : ℕ) : ℕ := (8 * (g + 1)) ^ 2 ^ g

def IsCoreArithmeticIffPred86 {d : ℕ} {Φ : Type} (B : ℕ) (ξ : Φ → MvPolynomial (Fin d) ℤ)
    (x : MvPolynomial (Fin d) ℤ) : Prop :=
  ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (θ Λ : ℝ) (z β : Fin d → F) (r : F), ArtinGaloisNs2378 w B θ →
    Function.Injective z → 0 ≤ Λ → (∀ i, w (mvpolyPolyDerivDef_50 (coeffDef_2 z) (polyCoeffSumDef z β) (ξ i)) ≤
      Λ * w (aeval (coeffDef_2 z) (ξ i))) → w (r * aeval z x) ≤ 1 → θ ^ B * w (r * mvpolyPolyDerivDef_50 z β x) ≤ Λ

def IsSumMvpolyPolyExistsPred {d : ℕ} {Φ : Type} (B g : ℕ) (ξ : Φ → MvPolynomial (Fin d) ℤ) : Prop :=
  (∀ a, ∃ i, ξ i = X a) ∧
  ∀ lam : Fin d → ℤ, (∀ a, (lam a).natAbs ≤ g) → IsCoreArithmeticIffPred86 B ξ (∑ a, C (lam a) * X a)

def IsMvpolyPolyExistsPred166 : Prop := ∀ (g d : ℕ) (x : MvPolynomial (Fin d) ℤ), d ≤ g →
  Bounded2 ((g + 2) ^ 2) x → ∃ ξ : (Option (Option (Fin d × Fin d)) → Fin (d ^ d + 1)) →
    MvPolynomial (Fin d) ℤ, (∀ i, Bounded2 (tower 2 ((g + 2) ^ 4)) (ξ i)) ∧
        IsCoreArithmeticIffPred86 (tower 2 ((g + 2) ^ 2)) ξ x

def IsMvpolyPolyExistsPred62 : Prop := ∀ g d : ℕ, d ≤ g →
  ∃ (Φ : Type) (_ : Fintype Φ) (ξ : Φ → MvPolynomial (Fin d) ℤ), d + card Φ ≤ 2 ^ (g + 3) ^ 4 ∧
    (∀ i, Bounded2 (tower 2 ((g + 3) ^ 4)) (ξ i)) ∧ IsSumMvpolyPolyExistsPred (tower 2 ((g + 3) ^ 2)) g ξ

def IsMvpolyPolyInjLePred : Prop := ∀ (B d m : ℕ) (F Φ : Type) [Field F] [NumberField F] (τ : F →+* ℂ)
    (z : Fin d → F)
  (R : Polynomial ℚ) (e v : Fin d → ℚ) (a : Fin d) (ξ : Φ → MvPolynomial (Fin d) ℤ), d ≤ B →
      IsSumMvpolyPolyExistsPred B 1 ξ →
  Function.Injective z → (∀ b, IsIntegral ℤ (z b)) → ArtinGaloisNs1054.IsPrimeDvdPred28 m (τ (z a)) →
      (coeffDef_2 z = fun i => (e i : F)) →
  ((polyCoeffSumDef z fun b => Polynomial.aeval (z b) R) = fun i => (v i : F)) →
  (∀ i, IsPadicNormPrimeMvpolyLePred (m * (B * B).factorial) e v (ξ i)) →
    IsIntegral ℤ (((B * B).factorial : F) * Polynomial.aeval (z a) R)

def IsMvpolyPolyCoeffLtPred4 : Prop := ∀ (B c d n m : ℕ) (Φ : Type) (π : Fin (n + 1) → Fin (n + 1))
    (z : Fin (n + 1) → ℂ)
  (ξ : Φ → MvPolynomial (Fin d) ℤ), n < B → (B * B).factorial * B ^ B < c →
      IsSumMvpolyPolyExistsPred B (n + 1) ξ → ArtinGaloisNs1054.IsAbelianHeightsLePred m π z →
  (minpoly ℚ (z 0)).natDegree = d → IsMvpolyPolyAbsEqZeroPred16 ξ c (m * (B * B).factorial) fun i : Fin d =>
      (minpoly ℚ (z 0)).coeff i

def IsExpCardNormExistsPred : Prop := ∀ (g n m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (J : ℝ)
  (T : Finset ℂ), n ≤ g → (tower 5 (6 * (g + 4) ^ 4 + 24) : ℕ) ≤ J → 0 < m → (m : ℝ) ≤ Real.exp J →
  (∀ t ∈ T, ∃ z, ArtinGaloisNs1054.IsAbelianHeightsLePred m π z ∧ ‖z‖ ≤ Real.exp (2 ^ (g + 4) ^ 2 * J) ∧ z 0 = t) →
    (T.card : ℝ) ≤ Real.exp (J / 2 ^ (g + 4) ^ 2)

def IsPolynomialRingsEqPred772 : Prop := CountingFields.IsDiscrFinrankPrimeLePred fun g => tower 6 (7 * (g + 4) ^ 4)

def IsPolynomialRingsEqPred608 : Prop := CountingFieldsBounds.AllCountsWith fun g => tower 6 ((g + 2) ^ 27)

def AbelianHeightsNs34 : Prop := CombinatoricsGraphNs518 → IsMvpolyPolyLogHeightLePred4 → WittSubspaceNs1166 → IsMvpolyPolyExpLePred8
def CombinatoricsGraphNs416 : Prop := PolynomialRingsNs1174 → PolynomialRingsNs608 → IsMvpolyPolyExpLePred8 → IsMvpolyPolyExpLePred10
def PolynomialRingsNs1354 : Prop := CombinatoricsGraphNs518 → IsMvpolyPolyProdExistsPred8 → IsMvpolyPolyCoeffExistsPred4 fun g => mvpolyPolyDef_958 (2 * g + 1)
def PolynomialRingsNs1254 : Prop := CombinatoricsGraphNs518 → PolynomialRingsNs200 → PolynomialRingsNs942 → CombinatoricsGraphNs22 → CombinatoricsGraphNs656 →
  (IsMvpolyPolyCoeffExistsPred4 fun g => mvpolyPolyDef_958 (2 * g + 1)) → IsMvpolyPolyExistsPred166
def PolynomialRingsNs1314 : Prop := CombinatoricsGraphNs518 → IsMvpolyPolyExistsPred166 → IsMvpolyPolyExistsPred62
def WittSubspaceNs968 : Prop := WittSubspaceNs430.TensorLiouvilleTellNs.WittSubspaceNs912 → ArtinGaloisNs1054.FinPlacePrimeStruct →
    CoreArithmeticNs1838 → CombinatoricsGraphNs1054 →
    IsMvpolyPolyInjLePred
def LinearRecurrenceNs70 : Prop := CoreArithmeticNs1838 → MatrixLinearNs1924 → IsPolyInjNatDegExistsPred → IsMvpolyPolyInjLePred →
    IsMvpolyPolyCoeffLtPred4
def IsPolynomialRingsEqPred722 : Prop :=
  CombinatoricsGraphNs890 → IsMvpolyPolyExistsPred62 → IsMvpolyPolyCoeffLtPred4 → IsMvpolyPolyExpLePred10 → IsExpCardNormExistsPred
def ArtinGaloisNs2260 : Prop := ArtinGaloisNs1054.DiscrPrimeStruct → IsDiscrFinrankLogExistsPred12 →
    IsExpCardNormExistsPred →
    IsPolynomialRingsEqPred772
def CoreArithmeticNs3706 : Prop := IsPolynomialRingsEqPred772 → IsPolynomialRingsEqPred608

structure CoreArithmeticStruct526 : Prop where
  witt_subspace_eq_of_mvpoly_poly_lem_350 : CombinatoricsGraphNs518
  IsDisjointAbsPrimeEventuallyPred : WittSubspaceNs430.WittSubspaceNs58.IsFinPlaceIdealNormIdealExistsPred2
  card_le_lem_860 : WittSubspaceNs430.TensorLiouvilleTellNs.WittSubspaceNs912
  radical : ArtinGaloisNs1054.FinPlacePrimeStruct
  discriminant : ArtinGaloisNs1054.DiscrPrimeStruct
  generated : IsDiscrFinrankLogExistsPred12
  mvpolyPolyDef_616 : CombinatoricsGraphNs890
  short : IsExpAbsExistsPred4
  roots : MatrixLinearNs188.WittSubspaceNs1034
  mono : PolynomialRingsNs1930.AbelianHeightsNs338.IsMatrixLePred4

structure WittSubspaceNs1034 : Prop where
  cut : PolynomialRingsNs1910
  mvpolyPolyDef_368 : MatrixLinearSystemNs2
  wittSubspaceDef_534 : WittSubspaceNs732
  height : AbelianHeightsNs400
  step : AbelianHeightsNs370
  frames : MatrixLinearNs2516
  val_fld_1070 : WittSubspaceNs954
  avoid : PolynomialRingsNs1174
  witt_subspace_eq_lem_3240 : WittSubspaceNs1166
  cells : PolynomialRingsNs608
  cluster : AbelianHeightsNs34
  count : CombinatoricsGraphNs416
  complex_analytic_iff_of_mvpoly_poly_lem_6 : PolynomialRingsNs1354
  speed : PolynomialRingsNs1254
  linear : PolynomialRingsNs1314
  integral : WittSubspaceNs968
  core_arithmetic_eq_lem_5498 : LinearRecurrenceNs70
  minimal : IsPolynomialRingsEqPred722
  core : ArtinGaloisNs2260
  all : CoreArithmeticNs3706

theorem polynomial_rings_prop_lem_74 (k : CoreArithmeticStruct526) (s : WittSubspaceNs1034) (convexMeasureDef_208 : PolynomialRingsNs1930.AbelianHeightsNs338.SumStruct158) :
    IsPolynomialRingsEqPred608 :=
  have val_fld_1070 := s.val_fld_1070 k.witt_subspace_eq_of_mvpoly_poly_lem_350 k.short
      (s.frames s.cut (s.step s.mvpolyPolyDef_368 (s.wittSubspaceDef_534 k.IsDisjointAbsPrimeEventuallyPred) k.mono s.height convexMeasureDef_208))
  have linear := s.linear k.witt_subspace_eq_of_mvpoly_poly_lem_350 (s.speed k.witt_subspace_eq_of_mvpoly_poly_lem_350 k.roots.dual k.roots.product k.roots.separation
    k.roots.vector (s.complex_analytic_iff_of_mvpoly_poly_lem_6 k.witt_subspace_eq_of_mvpoly_poly_lem_350 (k.roots.roots k.witt_subspace_eq_of_mvpoly_poly_lem_350)))
  s.all (s.core k.discriminant k.generated (s.minimal k.mvpolyPolyDef_616 linear
    (s.core_arithmetic_eq_lem_5498 k.roots.core_arithmetic_prop_of_prime_lem_8 k.roots.polyCoeffSumDef k.roots.split
    (s.integral k.card_le_lem_860 k.radical k.roots.core_arithmetic_prop_of_prime_lem_8 k.roots.strict))
        (s.count s.avoid s.cells (s.cluster k.witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_1070 s.witt_subspace_eq_lem_3240))))

end ExplicitBounds.CountingFieldsBounds.TowerConstants
