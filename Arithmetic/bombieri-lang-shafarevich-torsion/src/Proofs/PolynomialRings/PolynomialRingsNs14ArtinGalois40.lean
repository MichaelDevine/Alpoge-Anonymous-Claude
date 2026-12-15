module
public import Proofs.MatrixLinear.SharpFormSize

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm.PolynomialRingsNs14
open MvPolynomial Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst PolynomialRingsNs1760)
open Fintype (card)

def artinGaloisDef_40 (a A L : ℕ) : ℕ → ℕ
  | 0 => L
  | i + 1 => A * (artinGaloisDef_40 a A L i + sumDef_256 a 1) + 2

def absDef_430 (a A L m n : ℕ) : ℕ → ℕ
  | 0 => m + 1
  | k + 1 => 2 * (absDef_430 a A L m n k + 2) ^ size (A * (artinGaloisDef_40 a A L (n - k) + sumDef_256 a 1))

def artin_galois_eq_lem_56 (a A L m n i : ℕ) : ℕ := absDef_430 a A L m n (n - i)

def IsMvpolyPolyNeZeroPred36 (N m : ℕ) (J : ℝ) {ι : Type} (y : ι → ℚ) : Prop :=
  ∀ H : MvPolynomial ι ℤ, H ≠ 0 → Arithmetic2.ArtinGaloisNs60 N m J H → aeval y H ≠ 0

def System (X L : ℕ) {σ τ : Type} [Fintype τ] (p : σ → ℚ) (ω : τ → ℚ) (U : Finset τ) : Prop :=
  ∃ ρ : τ → MvPolynomial (σ ⊕ τ) ℤ, (∀ i, ConvexMeasurePermNs X (size L) (ρ i)) ∧ IsMvpolyPolyPropPred238 U (fun i => subst p (ρ i)) ω

def PolynomialRingsNs372 : Prop := ∀ (σ υ : Type) (p : σ → ℚ) (H : MvPolynomial (σ ⊕ υ) ℤ), H ≠ 0 → subst p H = 0 →
  ∃ H' : MvPolynomial σ ℤ, H' ≠ 0 ∧ H'.totalDegree ≤ H.totalDegree ∧ (∀ b, ∃ e, H'.coeff b = H.coeff e) ∧
    aeval p H' = 0

def MvpolyPolyTotDegStruct2 : Prop := ∀ (σ τ : Type) [Fintype τ] [DecidableEq τ] (p : σ → ℚ) (U : Finset τ)
  (ρ : τ → MvPolynomial (σ ⊕ τ) ℤ) (ω : τ → ℚ) (H : MvPolynomial (σ ⊕ U) ℤ),
  IsMvpolyPolyPropPred238 U (fun i => subst p (ρ i)) ω → subst p H ≠ 0 → aeval (Sum.elim p (ω ∘ Subtype.val)) H = 0 →
    ∃ j ∈ U, ∃ H' : MvPolynomial (σ ⊕ τ) ℤ, H'.totalDegree ≤ H.totalDegree ∧
      mvpolyPolySuppDef_48 H' ≤ H.totalDegree ^ H.totalDegree * mvpolyPolySuppDef_48 H ∧
      IsMvpolyPolyPropPred238 (U.erase j) (fun i => subst p (Function.update ρ j H' i)) ω

def PolynomialRingsNs1718 : Prop := ∀ (ι : Type) [Fintype ι] (a ℓ m X : ℕ) (J : ℝ) (H : MvPolynomial ι ℤ), card ι ≤ a → a ≤ ℓ →
  0 < m → 2 ≤ X → Arithmetic2.ArtinGaloisNs60 (size ℓ) m J H →
    size ℓ ^ size ℓ * mvpolyPolySuppDef_48 H ≤ max X ⌈Real.exp (J / m)⌉₊ ^ size (ℓ + 2)

def CoreArithmeticNs24 : Prop := ∀ (s : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (a X L ℓ m : ℕ) (J : ℝ) (p : Fin s → ℚ)
  (ω : τ → ℚ) (U : Finset τ), s + card τ ≤ a → a ≤ ℓ → L ≤ ℓ + 2 → 0 < m → 2 ≤ X → System X L p ω U →
  ¬ IsMvpolyPolyNeZeroPred36 (size ℓ) m J (Sum.elim p (ω ∘ Subtype.val : U → ℚ)) →
    ¬ IsMvpolyPolyNeZeroPred36 (size ℓ) m J p ∨ ∃ j ∈ U, System (max X ⌈Real.exp (J / m)⌉₊) (ℓ + 2) p ω (U.erase j)

def CoreArithmeticNs2638 : Prop := ∀ a A L i : ℕ, sumDef_256 a 3 ≤ A → 0 < L →
  L ≤ artinGaloisDef_40 a A L i ∧ artinGaloisDef_40 a A L i ≤ artinGaloisDef_40 a A L (i + 1) ∧ artinGaloisDef_40 a A L i + sumDef_256 a 1 ≤ A ^ (2 * i + 1) * L

def CoreArithmeticNs3482 : Prop := ∀ a A L n : ℕ, sumDef_256 a 3 ≤ A → 0 < L → n ≤ a →
  A * (artinGaloisDef_40 a A L n + sumDef_256 a 1) + n + 1 ≤ A ^ (2 * n + 2) * L

def IsLogLePred86 : Prop := ∀ (a A L m n X : ℕ) (J : ℝ), sumDef_256 a 3 ≤ A → 0 < L → 2 ≤ X → n ≤ a →
  ((m + 2) ^ size (A ^ (2 * n + 2) * L) : ℕ) * Real.log X ≤ J → ∀ i ≤ n,
    0 < artin_galois_eq_lem_56 a A L m n i ∧ m ≤ artin_galois_eq_lem_56 a A L m n i ∧
    4 * ((artin_galois_eq_lem_56 a A L m n i + 2) ^ size (A * (artinGaloisDef_40 a A L i + sumDef_256 a 1)) : ℕ) * Real.log X ≤ J ∧
    (i < n → artin_galois_eq_lem_56 a A L m n i = 2 * (artin_galois_eq_lem_56 a A L m n (i + 1) + 2) ^ size (A * (artinGaloisDef_40 a A L (i + 1) + sumDef_256 a 1)))

def IsIdealSumIdealFrequentlyPred : Prop := ∀ (s : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (a X L A m : ℕ) (J : ℝ) (p : Fin s → ℚ)
  (ω : τ → ℚ), s + card τ ≤ a → sumDef_256 a 3 ≤ A → a ≤ L → 0 < L → 2 ≤ X →
  ((m + 2) ^ size (A ^ (2 * card τ + 2) * L) : ℕ) * Real.log X ≤ J →
  IsMvpolyPolyNeZeroPred36 (size (A ^ (2 * card τ + 2) * L)) m J p →
    ∃ (U : Finset τ) (X' L' m' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' + sumDef_256 a 1 ≤ A ^ (2 * card τ + 1) * L ∧
      System X' L' p ω U ∧ ((m' + 2) ^ size (A * (L' + sumDef_256 a 1)) : ℕ) * Real.log X' ≤ J ∧
      IsMvpolyPolyNeZeroPred36 (size (A * (L' + sumDef_256 a 1))) m' J (Sum.elim p (ω ∘ Subtype.val : U → ℚ))

def CoreArithmeticNs116 : Prop := MvpolyPolySumStruct8 → MvpolyPolyStruct328 → IsIdealSumIdealFrequentlyPred → IsWittSubspaceLePred

def PolynomialRingsNs2186 : Prop := PolynomialRingsNs1760 → MvpolyPolyTotDegStruct2
def AbelianHeightsNs546 : Prop := PolynomialRingsNs372 → MvpolyPolyTotDegStruct2 → PolynomialRingsNs1718 → CoreArithmeticNs24
def CoreArithmeticNs3070 : Prop := CoreArithmeticNs2638 → CoreArithmeticNs3482 → IsLogLePred86
def PolynomialRingsNs706 : Prop := CoreArithmeticNs24 → CoreArithmeticNs2638 → IsLogLePred86 → IsIdealSumIdealFrequentlyPred

end Arithmetic2.V.SharpForm.PolynomialRingsNs14
