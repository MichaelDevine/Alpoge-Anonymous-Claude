import Proofs.LinearRecurrence.OneSymbolsPolyMatrixCoeff
import Proofs.WittSubspace.RelativeFormDefsOrder

noncomputable section
namespace Arithmetic2.RelativeForm
open Polynomial NumberField Module Arithmetic2.One Arithmetic2.AllDegreesForm
open AbcStatement (ht logarithmicRadical)

section Defs
variable (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

def coeffDef_90 (d : ℕ) (x₀ : F) : Fin d → k := fun i => (Algebra.lmul k F x₀).charpoly.coeff i

def matrixLinearDef_792 (x₀ : F) : ℝ := ht x₀ - logarithmicRadical x₀ - discrFinrankLogDef_4 F

variable {k} {d : ℕ}

def MatrixLinearNs108 (x₀ : F) (u : Fin d → k) : F :=
  let μ := rootMultiplicity x₀ ((sumDef_18 (coeffDef_90 k d x₀)).map (algebraMap k F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀ (derivative (hasseDeriv μ (sumDef_18 (coeffDef_90 k d x₀))))

def IsMvpolyPolyCoeffEqZeroPred2 (t u : Fin d → k) (γ : Fin d → PowerSeries k) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ linearRecurrenceDef_122 γ, PowerSeries.coeff 0 f = 0 → f = 0

def polynomialRingsDef_630 (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ) : k :=
  (∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.aeval t f

def IsMvpolyPolyFinPlaceExistsPred {σ ι : Type} [Fintype σ] (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → k) (v : Matrix σ (Fin d) k) : Prop :=
  ∀ c : σ → k, ∃ γ : Fin d → PowerSeries k, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, MvPolynomial.aeval a (ξ i) = 0 → MvPolynomial.aeval γ (ξ i) = 0

def LiesOver2 (P : FinitePlace F) (w : FinitePlace k) : Prop := ∃ m : ℕ, 0 < m ∧ ∀ z, P (algebraMap k F z) = w z ^ m
end Defs

def CoreArithmeticNs138 : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ wittSubspaceDef_38 d ∧
  (∀ i, V.EffectiveForm.Bounded2 (wittSubspaceDef_38 d) (ξ i)) ∧ ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (x₀ : F) (s : ℕ) (v : Matrix (Fin s) (Fin d) k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
    LinearIndependent k v.row → IsMvpolyPolyFinPlaceExistsPred ξ (coeffDef_90 k d x₀) v →
    IsInfPlaceFinPlaceFinrankExistsPred4 (fun i : {i // MvPolynomial.aeval (coeffDef_90 k d x₀) (ξ i) ≠ 0} => MvPolynomial.aeval (coeffDef_90 k d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, MvPolynomial.aeval (coeffDef_90 k d x₀) (MvPolynomial.pderiv l (ξ i)) * v b l)
      (s * matrixLinearDef_792 x₀ - wittSubspaceDef_38 d)

def PrimeCoeffNatDegStruct2 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (d n q : ℕ) (N : ℝ)
  (ρ : L) (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 → x ≠ 0 →
  (∀ s ∈ coeffAbsDef n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (coeffDef_40 s) ≤ 1) → q.Prime → d < q → IsNonarchimedean w →
  w q < 1 → 1 < N → w ρ ≤ 1 →
  (∀ s ∈ coeffAbsDef n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧ w (coeffDef_40 s - ρ * e) < 1) →
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧ w (coeffDef_40 x - ρ * e) < 1

def FinrankCoeffProdStruct : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Field L]
  [CharZero L] [IsAlgClosed L] [Algebra k L] (d : ℕ) (x₀ : F) (σ : Fin d ≃ (F →ₐ[k] L)) (u : Fin d → k)
  (γ : Fin d → PowerSeries k), finrank k F = d → IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    sumDef_18 (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (MatrixLinearNs108 x₀ u)

def ArtinGaloisNs2506 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) u γ → (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (algebraMap k F (polynomialRingsDef_630 (coeffDef_90 k d x₀) u f)) ≤ 1) →
    w (MatrixLinearNs108 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (MatrixLinearNs108 x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.aeval (coeffDef_90 k d x₀) f ≠ 0 →
        ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (coeffDef_90 k d x₀) f)) = N ^ (-e) ∧
          w (algebraMap k F (polynomialRingsDef_630 (coeffDef_90 k d x₀) u f - ρ * e)) < 1) → w x₀ = 1 → w (MatrixLinearNs108 x₀ u) < 1

def FinrankLinIndepMatrixStruct : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) k), finrank k F = d → LinearIndependent k v.row → (∀ b, ∃ γ, IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) (v b) γ) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L) (ψ : Fin s → F →ₐ[k] L),
      (Matrix.of fun b a => ψ a (MatrixLinearNs108 x₀ (v b))).det ≠ 0 ∧ ∀ C : Matrix (Fin s) (Fin s) k,
        (Matrix.of fun b a => ψ a (MatrixLinearNs108 x₀ ((C * v) b))).det =
          algebraMap k L C.det * (Matrix.of fun b a => ψ a (MatrixLinearNs108 x₀ (v b))).det

def WittSubspaceNs834 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (ι : K →+* L),
  (∃ (below : FinitePlace L → FinitePlace K) (m : FinitePlace L → ℕ), (∀ W, 0 < m W ∧ ∀ z, W (ι z) = below W z ^ m W) ∧
    ∀ w, ∃ s : Finset (FinitePlace L), (∀ W, W ∈ s ↔ below W = w) ∧ finrank ℚ K * ∑ W ∈ s, m W = finrank ℚ L) ∧
  ∀ f : InfinitePlace K → ℝ, (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, W.mult * f (W.comap ι) =
    finrank ℚ L * ∑ w : InfinitePlace K, w.mult * f w

def WittSubspaceNs342 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  (s : Finset (FinitePlace F)) (e : FinitePlace F → ℤ),
  (∀ P ∈ s, ∃ (w : FinitePlace k) (π : k), LiesOver2 P w ∧ order w π = 1 ∧ order P (algebraMap k F π) = e P) →
    ∑ P ∈ s, ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤ finrank ℚ F * discrFinrankLogDef_4 F

def WittSubspaceNs200 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → y ≠ 1 →
  ∑ w : InfinitePlace F, w.mult * Real.log (min (w y) (w (1 - y))) +
    ∑ᶠ P : FinitePlace F, Real.log (min (P y) (P (1 - y))) ≤ finrank ℚ F * (2 - ht y)

def FinPlaceIdealNormIdealStruct : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ) (x₀ : F),
  finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → ∃ (s : Finset (FinitePlace F)) (IsLogPrimeEqPred : FinitePlace F → ℝ), (∀ P ∉ s, IsLogPrimeEqPred P = 0) ∧
    ∑ P ∈ s, IsLogPrimeEqPred P ≤ finrank ℚ F * (logarithmicRadical x₀ + discrFinrankLogDef_4 F + 10 * (d + 1) ^ 3) ∧
    ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), LiesOver2 P w →
      (∀ t : k, ∃ γ, IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) (t • u) γ) → w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
      (∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (coeffDef_90 k d x₀) f ≠ 0 →
        w (polynomialRingsDef_630 (coeffDef_90 k d x₀) u f -
          c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (coeffDef_90 k d x₀) f)) ≤ 1) →
      P (MatrixLinearNs108 x₀ u) ≤ Real.exp (IsLogPrimeEqPred P) * min (P x₀) (P (1 - x₀))

def MvpolyPolyFinrankStruct44 : Prop := ∀ (k F ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s e : ℕ)
  (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  LinearIndependent k v.row → (∀ c : Fin s → k, ∃ γ, IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (coeffDef_90 k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (coeffDef_90 k d x₀) f ∧
      ∀ b, V b l / x l = polynomialRingsDef_630 (coeffDef_90 k d x₀) (v b) f) →
  IsInfPlaceFinPlaceFinrankExistsPred4 x V (s * matrixLinearDef_792 x₀ - wittSubspaceDef_38 d)

def IsWittSubspaceEqPred1474 : Prop := ProdStruct6 → CoeffNatDegProdStruct → CombinatoricsGraphNs658 → PrimeCoeffNatDegStruct2
def CombinatoricsGraphNs50 : Prop := PolynomialRingsNs2050 → CoeffNatDegProdStruct → FinrankCoeffProdStruct
def PolynomialRingsNs794 : Prop := PolynomialRingsNs2050 → FinrankCoeffProdStruct → PrimeCoeffNatDegStruct → CoeffNatDegStruct4 → PrimeCoeffNatDegStruct2 → ArtinGaloisNs2506
def MatrixLinearNs548 : Prop := FinrankCoeffProdStruct → FinrankLinIndepMatrixStruct
def IsWittSubspaceEqPred60 : Prop := ArtinGaloisNs2506 → WittSubspaceNs342 → FinPlaceIdealNormIdealStruct
def IsWittSubspaceEqPred1454 : Prop := ArtinGaloisNs2506 → FinrankLinIndepMatrixStruct → WittSubspaceNs834 → WittSubspaceNs200 → FinPlaceIdealNormIdealStruct → MvpolyPolyFinrankStruct44
def PolynomialRingsNs228 : Prop := PolynomialRingsNs2050 → MvpolyPolyFinrankStruct44 → CoreArithmeticNs138

end Arithmetic2.RelativeForm
