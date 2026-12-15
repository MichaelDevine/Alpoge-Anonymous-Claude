import Proofs.WittSubspace.RelativeFormDefsCoeff90
import Proofs.WittSubspace.CoreArithmeticNs138Matrix532

noncomputable section
namespace Arithmetic2.RelativeForm
open Polynomial NumberField Module Arithmetic2.One Arithmetic2.AllDegreesForm
open AbcStatement (ht logarithmicRadical)

def CoreArithmeticModelNs2 {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B) (W : FinitePlace B)
    (w : FinitePlace A) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, W (ι z) = w z ^ m

def matrixDef_786 {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Field L]
    [Algebra k L] {d s : ℕ} (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (v : Matrix (Fin s) (Fin d) k) : L :=
  (Matrix.of fun b a => ψ a (MatrixLinearNs108 x₀ (v b))).det

open Classical in
def idealNormIdealLogDef_4 {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) (e : FinitePlace F → ℤ) (P : FinitePlace F) : ℝ :=
  if P (d.factorial : F) = 1 then
    ((e P : ℝ) - 1 + if P x₀ = 1 ∧ P (1 - x₀) = 1 then 0 else 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)
  else e P * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) + d * Real.log (4 * d * 4 ^ d) -
    d * Real.log (P (d.factorial : F))

def IsFinPlacePropPred8 (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ) (x₀ : F)
    (IsLogPrimeEqPred : FinitePlace F → ℝ) : Prop :=
  ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), LiesOver2 P w →
    (∀ t : k, ∃ γ, IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) (t • u) γ) → w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
    (∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (coeffDef_90 k d x₀) f ≠ 0 →
      w (polynomialRingsDef_630 (coeffDef_90 k d x₀) u f -
        c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (coeffDef_90 k d x₀) f)) ≤ 1) →
    P (MatrixLinearNs108 x₀ u) ≤ Real.exp (IsLogPrimeEqPred P) * min (P x₀) (P (1 - x₀))

def IsMatrixPropPred36 (k : Type) {F ι : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s e : ℕ)
    (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k) : Prop :=
  finrank k F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent k v.row ∧
  (∀ c : Fin s → k, ∃ γ, IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (coeffDef_90 k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (coeffDef_90 k d x₀) f ∧
      ∀ b, V b l / x l = polynomialRingsDef_630 (coeffDef_90 k d x₀) (v b) f

def ArtinGaloisNs406 : Prop := ∀ (A B : Type) [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B),
  (∀ W : FinitePlace B, ∃ w, CoreArithmeticModelNs2 ι W w) ∧ (∀ W w w', CoreArithmeticModelNs2 ι W w → CoreArithmeticModelNs2 ι W w' → w = w') ∧
    ∀ w : FinitePlace A, ∃ π : A, order w π = 1

def WittSubspaceNs306 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F),
  (∀ z : F, z ≠ 0 → P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z)) ∧
    ∀ y z : F, z ≠ 0 → P y < P z → P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z

def WittSubspaceNs118 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F), ∃ q : ℕ, q.Prime ∧ P q < 1 ∧
  (∀ m : ℕ, ¬ q ∣ m → P m = 1) ∧ (q : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal

def WittSubspaceNs930 : Prop := ∀ (L : Type) [Field L] [NumberField L] (M : L), M ≠ 0 →
  ∑ W : InfinitePlace L, W.mult * Real.log (W M) + ∑ᶠ W : FinitePlace L, Real.log (W M) = 0

def FinPlaceFinrankSuppStruct : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (f : FinitePlace F → ℝ),
  (∀ v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below W = v) ∧ finrank ℚ F * ∑ W ∈ t, m W = finrank ℚ L) →
  (Function.support f).Finite →
    (finrank ℚ F : ℝ) * ∑ᶠ W, (m W : ℝ) * f (below W) = finrank ℚ L * ∑ᶠ v, f v

def MvpolyPolyFinPlaceStruct : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (P : FinitePlace F) (w : FinitePlace k) (π : k) (u : Fin d → k) (c : k) (e : ℕ), finrank k F = d →
  x₀ ≠ 0 → x₀ ≠ 1 → LiesOver2 P w → order w π = 1 → (∀ t : k, ∃ γ, IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) (t • u) γ) →
  w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
  (∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (coeffDef_90 k d x₀) f ≠ 0 →
    w (polynomialRingsDef_630 (coeffDef_90 k d x₀) u f -
      c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (coeffDef_90 k d x₀) f)) ≤ 1) →
  P (MatrixLinearNs108 x₀ u) * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P (MatrixLinearNs108 x₀ u) * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
        (P x₀ = 1 → P (MatrixLinearNs108 x₀ u) * P (algebraMap k F π) < 1)

def IsFinPlacePropPred10 (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (e : FinitePlace F → ℤ) : Prop :=
  ∀ P, ∃ (w : FinitePlace k) (π : k), LiesOver2 P w ∧ order w π = 1 ∧ order P (algebraMap k F π) = e P

def WittSubspaceNs476 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), IsFinPlacePropPred10 k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1), idealNormIdealLogDef_4 d x₀ e P ≤ finrank ℚ F * (10 * (d + 1) ^ 3)

def FinPlaceFinrankSumStruct : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), x₀ ≠ 0 → x₀ ≠ 1 → IsFinPlacePropPred10 k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) = 1), idealNormIdealLogDef_4 d x₀ e P ≤ finrank ℚ F * (logarithmicRadical x₀ + discrFinrankLogDef_4 F)

def FinPlaceSuppStruct : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ), x₀ ≠ 0 → x₀ ≠ 1 → IsFinPlacePropPred10 k e →
    (Function.support (idealNormIdealLogDef_4 d x₀ e)).Finite

def WittSubspaceNs740 : Prop := ArtinGaloisNs406 → WittSubspaceNs306 → WittSubspaceNs118 → MvpolyPolyFinPlaceStruct → WittSubspaceNs476 → FinPlaceFinrankSumStruct → FinPlaceSuppStruct →
  FinPlaceIdealNormIdealStruct

def MatrixDetProdStruct8 : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (s : ℕ) (N : Matrix (Fin s) (Fin s) L)
  (b : Fin s → ℝ), IsNonarchimedean v → (∀ a a', v (N a a') ≤ b a') → v N.det ≤ ∏ a', b a'

def IsFinPlaceMatrixEqPred : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (IsLogPrimeEqPred : FinitePlace F → ℝ) (W : FinitePlace L) (w : FinitePlace k)
  (P : Fin s → FinitePlace F) (m : Fin s → ℕ) (C : Matrix (Fin s) (Fin s) k), IsMatrixPropPred36 k d s e x₀ v x V →
  IsFinPlacePropPred8 k d x₀ IsLogPrimeEqPred → CoreArithmeticModelNs2 (algebraMap k L) W w → (∀ a z, W (ψ a z) = P a z ^ m a) →
  (∀ a, IsIdealNormIdealMatrixExistsPred w x ((C * V) a)) →
    W (matrixDef_786 x₀ ψ (C * v)) ≤ ∏ a, (Real.exp (IsLogPrimeEqPred (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a

def IsInfPlaceMatrixProdLePred : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L) (C : Matrix (Fin s) (Fin s) k),
  IsMatrixPropPred36 k d s e x₀ v x V → (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
    W (matrixDef_786 x₀ ψ (C * v)) ≤
      s.factorial * (4 * d * 4 ^ d) ^ (d * s) * ∏ a, min (W (ψ a x₀)) (W (1 - ψ a x₀))

def IsInfPlaceFinPlaceMatrixNeZeroPred : Prop := ∀ (k L σ ι : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [Fintype σ] [DecidableEq σ] (x : ι → k) (V : Matrix σ ι k) (M : L) (β : FinitePlace L → ℝ)
  (β' : InfinitePlace L → ℝ) (G : ℝ), M ≠ 0 → (Function.support β).Finite →
  (∀ C : Matrix σ σ k, C.det ≠ 0 →
    (∀ (w : FinitePlace k) (W : FinitePlace L), CoreArithmeticModelNs2 (algebraMap k L) W w → (∀ a, IsIdealNormIdealMatrixExistsPred w x ((C * V) a)) →
      β W ≤ -Real.log (W (algebraMap k L C.det * M))) ∧
    ∀ W : InfinitePlace L, (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
      β' W ≤ -Real.log (W (algebraMap k L C.det * M))) →
  finrank ℚ L * G ≤ ∑ᶠ W, β W + ∑ W, W.mult * β' W → IsInfPlaceFinPlaceFinrankExistsPred4 x V G

def FinPlaceSumStruct2 : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (s : ℕ) (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (IsLogPrimeEqPred : FinitePlace F → ℝ)
  (S : Finset (FinitePlace F)) (B : ℝ) (below : Fin s → FinitePlace L → FinitePlace F) (m : Fin s → FinitePlace L → ℕ),
  x₀ ≠ 0 → x₀ ≠ 1 → (∀ P ∉ S, IsLogPrimeEqPred P = 0) → ∑ P ∈ S, IsLogPrimeEqPred P ≤ B →
  (∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W) →
  (∀ a v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below a W = v) ∧
    finrank ℚ F * ∑ W ∈ t, m a W = finrank ℚ L) →
  ∑ᶠ W, ∑ a, (m a W : ℝ) * (IsLogPrimeEqPred (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) ≤
    s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)

def CoreArithmeticNs3678 : Prop := ∀ d s : ℕ, s ≤ d →
  s * (2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d)) + Real.log s.factorial ≤ wittSubspaceDef_38 d

def WittSubspaceNs700 : Prop := FinrankLinIndepMatrixStruct → WittSubspaceNs834 → FinPlaceIdealNormIdealStruct → IsFinPlaceMatrixEqPred → IsInfPlaceMatrixProdLePred → IsInfPlaceFinPlaceMatrixNeZeroPred →
  FinPlaceSumStruct2 → CoreArithmeticNs3678 → MvpolyPolyFinrankStruct44

def IsWittSubspaceEqPred220 : Prop := ArtinGaloisNs2506 → WittSubspaceNs306 → MvpolyPolyFinPlaceStruct
def IsWittSubspaceEqPred122 : Prop := WittSubspaceNs342 → FinPlaceFinrankSumStruct
def WittSubspaceNs876 : Prop := WittSubspaceNs342 → FinPlaceSuppStruct
def WittSubspaceNs416 : Prop := MatrixDetProdStruct8 → ArtinGaloisNs406 → IsFinPlaceMatrixEqPred
def WittSubspaceNs346 : Prop := ArtinGaloisNs2506 → Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138.CombinatoricsGraphNs990 → IsInfPlaceMatrixProdLePred
def WittSubspaceNs566 : Prop := WittSubspaceNs834 → WittSubspaceNs930 → FinPlaceFinrankSuppStruct → IsInfPlaceFinPlaceMatrixNeZeroPred
def WittSubspaceNs1108 : Prop := WittSubspaceNs834 → FinPlaceFinrankSuppStruct → WittSubspaceNs200 → FinPlaceSumStruct2

end Arithmetic2.RelativeForm
