import Proofs.ConvexMeasure.MilnorWoodCoreArithmetic1216
import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14
import Proofs.MatrixLinear.Count2MvpolyPolySubmodule
import Proofs.PolynomialRings.MatrixLinearNs116SchemesCurvesNs708
import Proofs.PolynomialRings.MatrixLinearNs110ProdSumProd

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood
open Hyperbolic (Space2 matrixNormSumDef)

section
variable {X Y : Type} [TopologicalSpace X] {n : ℕ}

def MatrixLinearNs626.comp (U : MatrixLinearNs626 X n) (x : X) : MatrixLinearNs626 X n := ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩

def MatrixLinearNs626.VanishesAt (U : MatrixLinearNs626 X n) (f : X → ℂ) (x : X) (μ : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ z in 𝓝[U.Ω] x, ‖f z‖ ≤ C * ‖U.p z - U.p x‖ ^ μ

def MatrixLinearNs626.ConvexMeasureNs280 (U : MatrixLinearNs626 X (n + 1)) (c : ℕ) (x : X) (μ : ℕ) : Prop := ∃ c' : ℕ, ∀ l : ℕ,
  ∃ F : Fin ((l * μ + n).choose (n + 1)) → X → ℂ, (∀ i, F i ∈ U.core_arithmetic_eq_lem_244 (((l * c + c' : ℕ) : ℝ) • U.α)) ∧
    ∀ a : Fin ((l * μ + n).choose (n + 1)) → ℂ, U.VanishesAt (∑ i, a i • F i) x (l * μ) → a = 0

def MatrixLinearNs626.ArtinGaloisStruct12 (U : MatrixLinearNs626 X n) (c : ℕ) (x : X) (μ : ℕ) : Set X :=
  {z ∈ U.Ω | ∀ f ∈ U.core_arithmetic_eq_lem_244 ((c : ℝ) • U.α), U.VanishesAt f x μ → f z = 0}

def MatrixLinearNs626.ArtinGaloisNs3030 (U : MatrixLinearNs626 X n) (c : ℕ) : Prop :=
  ∀ x₀ ∈ U.Ω, ∃ f ∈ U.core_arithmetic_eq_lem_244 ((c : ℝ) • U.α), f x₀ = 1 ∧ ∀ x ∈ U.abs_le_lem_6 (U.p x₀), x ≠ x₀ → f x = 0

def polynomialRingsDef_812 {W B : Type} (a : Y → B) (b : W → B) (z : {z : Y × W // a z.1 = b z.2}) : Y := z.1.1

end

namespace Core

structure IsMvpolyPolyDegLtPred4 : Prop where
  witt_subspace_le_lem_306 : CoreArithmeticNs56.IsMatrixLinearExistsPred442
  val_fld_2960 : CoreArithmeticNs56.IsMatrixLinearNeZeroPred8
  val_fld_4584 : CoreArithmeticNs56.IsMatrixLinearFrequentlyPred4
  val_fld_806 : CoreArithmeticNs56.IsTendstoLePred
  val_fld_3864 : CoreArithmeticNs56.IsMatrixLinearIffPred108
  common : CoreArithmeticNs56.ConvexMeasureNs28
  val_fld_5936 : CoreArithmeticNs56.IsMatrixLinearLePred102
  val_fld_5310 : CoreArithmeticNs56.FinrankSubmoduleStruct22
  abelian_heights_ne_zero_lem_372 : CoreArithmeticNs56.IsMatrixLinearLePred16
  val_fld_4920 : CoreArithmeticNs56.IsMatrixLinearLePred64
  evaluation : CoreArithmeticNs56.IsPrimeEqPred
  abelian_heights_exists_lem_166 : CoreArithmeticNs56.PolynomialRingsNs910
  val_fld_6080 : CoreArithmeticNs56.IsMatrixLinearExistsPred244
  val_fld_3442 : CoreArithmeticNs56.DiffDerivStruct
  val_fld_2430 : CoreArithmeticNs56.IsSumLePred68
  dual : CoreArithmeticNs56.Dual
  lowerBound : CoreArithmeticNs56.CoreArithmeticNs166
  limit : CoreArithmeticNs56.WittSubspaceNs58
  abelian_heights_eq_lem_3072 : MatrixLinearNs116.HeightGap
  val_fld_614 : Count2.ContExpStruct
  core_arithmetic_eq_lem_3834 : Count2.SumStruct160
  core_arithmetic_eq_lem_5708 : MatrixLinearNs110.PolynomialRingsStruct260
  val_fld_500 : MatrixLinearNs110.IsSumExistsPred128

def IsMvpolyPolyExistsPred258 : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ c : ℕ, ∀ (X : Type) [TopologicalSpace X]
  (U : MatrixLinearNs626 X n), U.IsMvpolyPolyAbsNeZeroPred2 → U.Δ = Δ → U.ArtinGaloisNs3030 c

def WittSubspaceNs48 : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n), U.IsMvpolyPolyAbsNeZeroPred2 → ∀ x ∈ U.Ω,
  (∀ f, U.ComplexAnalyticNs154 f → ∃ q : MvPolynomial (Fin n) ℂ, U.VanishesAt (fun z => f z - MvPolynomial.eval (U.p z - U.p x) q) x μ) ∧
  (∀ q : MvPolynomial (Fin n) ℂ, U.VanishesAt (fun z => MvPolynomial.eval (U.p z - U.p x) q) x μ ↔
    q ∈ Ideal.span (range MvPolynomial.X) ^ μ) ∧
  ∀ A : Submodule ℂ (X → ℂ), (∀ f ∈ A, U.ComplexAnalyticNs154 f) → ∃ l : A →ₗ[ℂ] (Fin ((μ + n - 1).choose n) → ℂ),
    ∀ f, l f = 0 → U.VanishesAt f.1 x μ

def IsNcardAbsExistsPred30 : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n), U.IsMvpolyPolyAbsNeZeroPred2 → U.ArtinGaloisNs3030 c →
  ∀ x ∈ U.Ω, (∀ ξ, (U.ArtinGaloisStruct12 c x μ ∩ U.abs_le_lem_6 ξ).ncard ≤ (μ + n - 1).choose n) ∧ ∃ (r : ℕ) (g : Fin r → X → ℂ),
    (∀ i, g i ∈ U.core_arithmetic_eq_lem_244 ((c : ℝ) • U.α) ∧ U.VanishesAt (g i) x μ) ∧ U.ArtinGaloisStruct12 c x μ = {z ∈ U.Ω | ∀ i, g i z = 0}

def IsMvpolyPolyIdealExistsPred20 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (g : Fin r → X → ℂ), U.IsMvpolyPolyAbsNeZeroPred2 →
  (∀ i, U.MatrixLinearNs1264 (g i)) → ∃ I : Ideal (MvPolynomial (Fin n) ℂ),
    U.p '' {z ∈ U.Ω | ∀ i, g i z = 0} = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0} ∧
    ∀ Q ∈ I, ∃ a : Fin r → X → ℂ, (∀ i, U.ComplexAnalyticNs154 (a i)) ∧ ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) Q = ∑ i, a i z * g i z

def ArtinGaloisNs1676 : Prop := ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (Δ : MvPolynomial (Fin n) ℂ),
  {ξ : Space2 n | MvPolynomial.eval ξ Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite →
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (u : Fin n → K) (i : Fin n), IsTranscendenceBasis ℂ ![u i] ∧
      IntermediateField.adjoin ℂ (range u) = ⊤ ∧ MvPolynomial.aeval u Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.aeval u Q = 0

def IsMvpolyPolyIdealExistsPred114 : Prop := ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (Δ : MvPolynomial (Fin n) ℂ),
  {ξ : Space2 n | MvPolynomial.eval ξ Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (C : MatrixLinearNs626 Y 1) (γ : Y → Space2 n) (i : Fin n), C.IsMatrixLinearEqPred1430 ∧ Continuous γ ∧
      (∀ l, C.MatrixLinearNs1264 fun y => γ y l) ∧ ∀ y, γ y i = C.p y 0 ∧ MvPolynomial.eval (γ y) Δ ≠ 0 ∧
        ∀ Q ∈ I, MvPolynomial.eval (γ y) Q = 0

def IsContNcardMemPred : Prop := ∀ (k d : ℕ) (Y W B : Type) [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace B]
  (C : MatrixLinearNs626 Y k) (a : Y → B) (b : W → B) (O : Set B), Continuous a → MapsTo a C.Ω O → IsCoveringMapOn b O →
    IsCoveringMapOn (polynomialRingsDef_812 a b) C.Ω ∧ ((∀ t ∈ O, (b ⁻¹' {t}).encard = d) → C.AbelianHeightsNs8 (polynomialRingsDef_812 a b) d)

def IsContEventuallyPred6 : Prop := ∀ (n N : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : TowerConstants X) (U : MatrixLinearNs626 X n)
  (C : MatrixLinearNs626 Y 1) (ι : Y → X), A.ContStruct12 U → C.IsMatrixLinearEqPred1430 → Continuous ι → MapsTo ι C.Ω U.Ω →
  (∀ i, C.MatrixLinearNs1264 fun y => U.p (ι y) i) → (¬ ∃ ξ, ∀ y ∈ C.Ω, U.p (ι y) = ξ) → ∀ᶠ j in atTop,
    ∀ z ∈ (C.pull (polynomialRingsDef_812 ι (A.proj j))).Ω, N < ((C.pull (polynomialRingsDef_812 ι (A.proj j))).comp z).deg_ne_lem

def IsMvpolyPolyIdealEventuallyPred : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstants X) (U : MatrixLinearNs626 X n)
  (I : Ideal (MvPolynomial (Fin n) ℂ)), U.IsMvpolyPolyAbsNeZeroPred2 → A.ContStruct12 U →
  {ξ : Space2 n | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite → ∀ᶠ j in atTop,
    ∀ (r : ℕ) (g : Fin r → A.CoreArithmeticNs172 j → ℂ), (∀ i, (U.pull (A.proj j)).MatrixLinearNs1264 (g i)) →
      (∀ ξ, {z ∈ (U.pull (A.proj j)).abs_le_lem_6 ξ | ∀ i, g i z = 0}.ncard ≤ N) → ∃ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 ∧
        (∀ Q ∈ I, MvPolynomial.eval ξ Q = 0) ∧ ∀ z ∈ (U.pull (A.proj j)).abs_le_lem_6 ξ, ∃ i, g i z ≠ 0

def AbelianHeightsNs284 : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstants X) (U : MatrixLinearNs626 X n) (z : A.Z),
  U.IsMvpolyPolyAbsNeZeroPred2 → A.ContStruct12 U → (∀ j, (U.pull (A.proj j)).ArtinGaloisNs3030 c) → A.π z ∈ U.Ω →
    ∃ j, ((U.pull (A.proj j)).ArtinGaloisStruct12 c (Quotient.mk'' z) μ).Finite

def IsMvpolyPolyAbsExistsPred54 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (g : Fin r → X → ℂ), U.IsMvpolyPolyAbsNeZeroPred2 →
  (∀ i, U.MatrixLinearNs1264 (g i)) → {z ∈ U.Ω | ∀ i, g i z = 0}.Finite → ∀ x ∈ U.Ω, ∃ (e : ℕ) (u : MvPolynomial (Fin n) ℂ),
    MvPolynomial.eval (U.p x) u ≠ 0 ∧ ∀ k, ∃ a : Fin r → X → ℂ, (∀ i, U.ComplexAnalyticNs154 (a i)) ∧
      ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) u * (U.p z k - U.p x k) ^ e = ∑ i, a i z * g i z

def IsMvpolyPolyIdealExistsPred52 : Prop := ∀ (n r e l T : ℕ) (g : Fin r → MvPolynomial (Fin n) ℂ) (J : Ideal (MvPolynomial (Fin n) ℂ)),
  Ideal.span (range g) ^ l ≤ J → (∀ k, MvPolynomial.X k ^ e ∈ Ideal.span (range g) ⊔ J) → n * e ≤ T → ∀ q,
    ∃ q' ∈ Submodule.span ℂ {h | ∃ (β : Fin r → ℕ) (s : MvPolynomial (Fin n) ℂ), ∑ i, β i ≤ l ∧ s.totalDegree ≤ T ∧
      h = s * ∏ i, g i ^ β i}, q - q' ∈ J

def PolynomialRingsNs534 : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)), U.IsMvpolyPolyAbsNeZeroPred2 →
  U.ArtinGaloisNs3030 c → ∀ x ∈ U.Ω, (U.ArtinGaloisStruct12 c x μ).Finite → U.ConvexMeasureNs280 c x μ ∧ (U.comp x).ConvexMeasureNs280 c x μ

def IsAbsExistsPred26 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstants X) (U : MatrixLinearNs626 X (n + 1)), U.IsMatrixLinearEqPred1430 →
  A.ContStruct12 U → ∃ c : ℕ, ∀ μ : ℕ, ∃ (i : ℕ) (z : A.CoreArithmeticNs172 i), A.proj i z ∈ U.Ω ∧ volume ((U.p ∘ A.proj i) ''
    {w ∈ ((U.pull (A.proj i)).comp z).Ω | ((U.pull (A.proj i)).comp z).ConvexMeasureNs280 c w μ}) ≠ 0

def IsMvpolyPolyExistsPred288 : Prop := ∀ (n c μ t r : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (Λ : X → ℝ)
  (x : Fin r → X), U.IsMatrixLinearEqPred1430 → U.ConvexMeasureAlgebraNs Λ → 0 < t → (∀ i, x i ∈ U.Ω ∧ U.ConvexMeasureNs280 c (x i) (t * μ) ∧ ∃ k : ℕ, 0 < k ∧
    ∃ σ ∈ U.core_arithmetic_eq_lem_244 ((k : ℝ) • Λ), σ (x i) ≠ 0 ∧ ∀ j < i, U.VanishesAt σ (x j) (k * μ)) →
    r * μ ^ (n + 1) ≤ U.convex_measure_eq_lem_7024 (Λ + (c / t : ℝ) • U.α)

def IsMvpolyPolyInjExistsPred12 : Prop := ∀ (n c μ t : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (Λ : X → ℝ), U.IsMatrixLinearEqPred1430 →
  U.ConvexMeasureAlgebraNs Λ → 0 < μ → 0 < t → volume (U.p '' {w ∈ U.Ω | U.ConvexMeasureNs280 c w (t * μ)}) ≠ 0 → ∃ (r : ℕ) (x : Fin r → X),
    Function.Injective x ∧ (∀ i, x i ∈ U.Ω) ∧ r * μ ^ (n + 1) ≤ U.convex_measure_eq_lem_7024 (Λ + (c / t : ℝ) • U.α) ∧
      ∀ k : ℕ, 0 < k → ∀ σ ∈ U.core_arithmetic_eq_lem_244 ((k : ℝ) • Λ), (∀ i, U.VanishesAt σ (x i) (k * μ)) → σ = 0

def IsMvpolyPolyInjExistsPred6 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (x : Fin r → X),
  U.IsMatrixLinearEqPred1430 → Function.Injective x → (∀ i, x i ∈ U.Ω) → ∃ (V : MatrixLinearNs626 X (n + 1)) (χ : X → ℝ),
    U.IsCoeffEqZeroPred6 V 1 ∧ V.p = U.p ∧ V.MatrixLinearNs48 χ ∧
    (∀ (Λ : X → ℝ) (μ : ℕ), U.ConvexMeasureAlgebraNs Λ → ∀ f ∈ V.core_arithmetic_eq_lem_244 (Λ + (μ : ℝ) • χ),
      ∃ g ∈ U.core_arithmetic_eq_lem_244 Λ, EqOn g f V.Ω ∧ ∀ i, U.VanishesAt g (x i) μ) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ), U.AbelianHeightsNs8 π d → U.ConvexMeasureAlgebraNs L →
      dim ((U.pull π).core_arithmetic_eq_lem_244 (L ∘ π)) ≤ dim ((V.pull π).core_arithmetic_eq_lem_244 ((L + (μ : ℝ) • χ) ∘ π)) + r * (d * (μ + n).choose (n + 1))

def CoreArithmeticNs212 : Prop := ∀ (n c μ t i : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstants X) (U : MatrixLinearNs626 X (n + 1)) (ψ : X → ℝ)
  (V : MatrixLinearNs626 (A.CoreArithmeticNs172 i) (n + 1)) (L : A.CoreArithmeticNs172 i → ℝ), A.ConvexMeasureNs48 U ψ → V.IsMatrixLinearEqPred1430 → MapsTo (A.proj i) V.Ω U.Ω →
  V.p = U.p ∘ A.proj i → V.ConvexMeasureAlgebraNs (ψ ∘ A.proj i) → V.MatrixLinearNs48 L → 0 < μ → 0 < t →
  volume (V.p '' {w ∈ V.Ω | V.ConvexMeasureNs280 c w (t * μ)}) ≠ 0 → ∀ η > (0 : ℝ), ∀ᶠ j in atTop, ∀ h : i ≤ j,
    (dim ((V.pull (A.matrix_linear_eq_lem_192 h)).core_arithmetic_eq_lem_244 (L ∘ A.matrix_linear_eq_lem_192 h)) : ℝ) ≤ (A.N j).relIndex (A.N i) * ((μ + n).choose (n + 1) /
      μ ^ (n + 1) * V.convex_measure_eq_lem_7024 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • V.α) + η)

def MatrixLinearNs1894 : Prop := ∀ (n i : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstants X) (U : MatrixLinearNs626 X (n + 1))
  (z : A.CoreArithmeticNs172 i), U.IsMatrixLinearEqPred1430 → A.proj i z ∈ U.Ω → ∃ r : ℕ, r ≤ (A.N i).index ∧ ∀ φ, U.ConvexMeasureAlgebraNs φ →
    r * ((U.pull (A.proj i)).comp z).convex_measure_eq_lem_7024 (φ ∘ A.proj i) ≤ (U.pull (A.proj i)).convex_measure_eq_lem_7024 (φ ∘ A.proj i) ∧ ∀ j (h : i ≤ j),
      dim ((U.pull (A.proj j)).core_arithmetic_eq_lem_244 (φ ∘ A.proj j)) ≤
        r * dim ((((U.pull (A.proj i)).comp z).pull (A.matrix_linear_eq_lem_192 h)).core_arithmetic_eq_lem_244 (φ ∘ A.proj j))

def IsMatrixLinearPropPred40 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstants X) (U : MatrixLinearNs626 X (n + 1)) (ψ L : X → ℝ),
  U.IsMatrixLinearEqPred1430 → A.ConvexMeasureNs48 U ψ → A.ContStruct12 U → U.ConvexMeasureAlgebraNs ψ → U.MatrixLinearNs48 L → ∀ η > (0 : ℝ), ∀ᶠ j in atTop,
    ((n + 1).factorial * dim ((U.pull (A.proj j)).core_arithmetic_eq_lem_244 (L ∘ A.proj j)) : ℝ) ≤
      (A.N j).index * (U.convex_measure_eq_lem_7024 (L - (1 / 2 : ℝ) • ψ) + η)

def ExpStruct10 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : MatrixLinearNs626 X 1) (κ θ : X → ℝ) (m : ℝ), C.IsMvpolyPolyAbsNeZeroPred2 →
  C.MatrixLinearNs48 κ → C.ConvexMeasureAlgebraNs θ → 0 < m → (∀ σ a, C.IsMvpolyPolyCoeffEqZeroPred2 σ → (∀ ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ s) ≠ ξ) →
    IsLogNormAbsEventuallyPred σ θ a → a = 0 ∨ a ≤ -m) → C.mass_2 (fun x => ENNReal.ofReal (Real.exp (κ x - θ x / m))) < ⊤ →
    C.degree_2 κ - 2 * C.degree_2 θ / m ≤ 2 * C.genus

def ArtinGaloisNs1018 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstants X) (U V : MatrixLinearNs626 X (n + 1)) (J : X → ℂ)
  (κ θ : X → ℝ), U.IsMatrixLinearEqPred1430 → U.MatrixLinearNs48 κ → U.MatrixLinearNs48 θ → A.IsCoreArithmeticFrequentlyPred U θ →
  (∀ ε > (0 : ℝ), U.mass_2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤) → U.IsCoeffEqZeroPred6 V J → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, ∀ᶠ L in polynomial_rings_exists_of_prime_lem n,
      (A.N j).index * (n * V.deg_ne_lem + (V.IsAbsEventuallyPred14 κ - η)) ≤ 2 * ((V.pull (A.proj j)).poly_eq_lem_2 L).genus

def ArtinGaloisNs76 : Prop := ∀ (n m M : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstants X) (U V : MatrixLinearNs626 X (n + 1))
  (ψ κ θ : X → ℝ) (v : ℤ × ℤ × ℤ), A.IsMatrixLinearExistsPred468 U ψ κ θ m → U.Below V (U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ v) → ∀ η > (0 : ℝ),
  ∃ R : ℕ → ℝ, (∀ k : ℕ, 1 ≤ k → k * V.deg_ne_lem + (n * V.deg_ne_lem + (V.IsAbsEventuallyPred14 κ - η)) / 2 ≤ (fwdDiff 1)^[n] R k) ∧
    (∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ (n + 1) * V.deg_ne_lem - (2 * n + 4) * k ^ n * ((n + 1) * V.IsAbsEventuallyPred14 U.α) ≤ (n + 1).factorial * R k) ∧
    ∀ k ≤ M, (n + 1).factorial * R k ≤ U.convex_measure_eq_lem_7024 (κ + (k : ℝ) • U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η

def IsMatrixLinearExistsPred118 : Prop := ∀ (n c l : ℕ) (X : Type) [TopologicalSpace X] (U V' : MatrixLinearNs626 X (n + 1)) (Λ : X → ℝ),
  U.IsMatrixLinearEqPred1430 → U.ConvexMeasureAlgebraNs Λ → U.PolynomialRingsNs34 Λ c → 0 < l → U.Below V' ((l : ℝ) • Λ) →
    ∃ V, U.Below V (Λ + (c + 1 : ℝ) • U.α) ∧ V'.deg_ne_lem / l ^ (n + 1) + (c + 1) * ((n + 1) * V'.IsAbsEventuallyPred14 U.α / l ^ n) ≤ V.deg_ne_lem

def IsPolynomialRingsEqPred452 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → IsNormExistsPred66 → IsMvpolyPolyExistsPred258

def IsPolynomialRingsEqPred816 : Prop := CoreArithmeticNs134 → WittSubspaceNs48

def IsPolynomialRingsEqPred1512 : Prop := CoreArithmeticNs134 → WittSubspaceNs48 → IsNcardAbsExistsPred30

def IsPolynomialRingsEqPred418 : Prop := CoreArithmeticNs134 → IsMvpolyPolyIdealExistsPred20

def IsPolynomialRingsEqPred1082 : Prop := IsMvpolyPolyDegLtPred4 → ArtinGaloisNs1676 → IsMvpolyPolyIdealExistsPred114

def IsPolynomialRingsEqPred782 : Prop := CoreArithmeticNs134 → ArtinGaloisNs1702 → IsContNcardMemPred → IsContEventuallyPred6

def IsPolynomialRingsEqPred476 : Prop := CoreArithmeticNs134 → ArtinGaloisNs1702 → IsContExistsPred10 → IsMvpolyPolyIdealExistsPred114 → IsContNcardMemPred → IsContEventuallyPred6 → IsMvpolyPolyIdealEventuallyPred

def IsAbelianHeightsEqPred540 : Prop := CoreArithmeticNs134 → ArtinGaloisNs1702 → IsNcardAbsExistsPred30 → IsMvpolyPolyIdealExistsPred20 → IsMvpolyPolyIdealEventuallyPred → AbelianHeightsNs284

def IsPolynomialRingsEqPred678 : Prop := IsMvpolyPolyIdealExistsPred20 → IsMvpolyPolyAbsExistsPred54

def IsPolynomialRingsEqPred1416 : Prop := CoreArithmeticNs134 → WittSubspaceNs48 → IsNcardAbsExistsPred30 → IsMvpolyPolyAbsExistsPred54 → IsMvpolyPolyIdealExistsPred52 → PolynomialRingsNs534

def IsPolynomialRingsEqPred1702 : Prop := CoreArithmeticNs134 → ArtinGaloisNs1702 → IsMvpolyPolyExistsPred258 → AbelianHeightsNs284 → PolynomialRingsNs534 → IsAbsExistsPred26

def IsMatrixLinearEqPred530 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → IsMvpolyPolyExistsPred288

def IsMatrixLinearEqPred1890 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → IsMvpolyPolyExistsPred288 → IsMvpolyPolyInjExistsPred12

def IsMatrixLinearEqPred506 : Prop := CoreArithmeticNs134 → CoreArithmeticNs2632 → WittSubspaceNs48 → IsMvpolyPolyInjExistsPred6

def IsMatrixLinearEqPred1520 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → ArtinGaloisNs1702 → IsMvpolyPolyInjExistsPred12 → IsMvpolyPolyInjExistsPred6 → CoreArithmeticNs212

def PolynomialRingsNs1872 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → ArtinGaloisNs1702 → MatrixLinearNs1894

def IsMatrixLinearEqPred1814 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → ArtinGaloisNs1702 → IsAbsExistsPred26 → CoreArithmeticNs212 → MatrixLinearNs1894 → IsMatrixLinearPropPred40

def IsPolynomialRingsEqPred110 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → ExpStruct10

def IsMatrixLinearEqPred614 : Prop := CoreArithmeticNs134 → CoreArithmeticNs2632 → IsMvpolyPolyDegLtPred4 → ArtinGaloisNs1702 → IsContExistsPred10 → ExpStruct10 → ArtinGaloisNs1018

def IsCoreArithmeticEqPred2890 : Prop := CoreArithmeticNs134 → CoreArithmeticNs2632 → IsMvpolyPolyDegLtPred4 → ArtinGaloisNs1702 → IsMatrixLinearPropPred40 → ArtinGaloisNs1018 → ArtinGaloisNs76

def IsMatrixLinearEqPred1682 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → IsMatrixLinearExistsPred118

def IsPolynomialRingsEqPred1128 : Prop := CoreArithmeticNs134 → IsMvpolyPolyDegLtPred4 → ArtinGaloisNs76 → IsMatrixLinearExistsPred118 → IsConvexMeasureEqPred208

structure WittSubspaceNs1034 : Prop where
  artin_galois_eq_lem_950 : ArtinGaloisNs1676
  val_fld_4246 : IsContNcardMemPred
  val_fld_2498 : IsMvpolyPolyIdealExistsPred52
  val_fld_564 : IsPolynomialRingsEqPred452
  taylor : IsPolynomialRingsEqPred816
  val_fld_3266 : IsPolynomialRingsEqPred1512
  val_fld_6734 : IsPolynomialRingsEqPred418
  val_fld_2924 : IsPolynomialRingsEqPred1082
  val_fld_5686 : IsPolynomialRingsEqPred782
  uncovered : IsPolynomialRingsEqPred476
  val_fld_32 : IsAbelianHeightsEqPred540
  primary : IsPolynomialRingsEqPred678
  val_fld_2840 : IsPolynomialRingsEqPred1416
  val_fld_364 : IsPolynomialRingsEqPred1702
  val_fld_5866 : IsMatrixLinearEqPred530
  val_fld_2656 : IsMatrixLinearEqPred1890
  val_fld_590 : IsMatrixLinearEqPred506
  star : IsMatrixLinearEqPred1520
  components : PolynomialRingsNs1872
  deep : IsMatrixLinearEqPred1814
  val_fld_264 : IsPolynomialRingsEqPred110
  artin_galois_eq_lem_1622 : IsMatrixLinearEqPred614
  between : IsCoreArithmeticEqPred2890
  val_fld_4762 : IsMatrixLinearEqPred1682
  core_arithmetic_eq_lem_23648 : IsPolynomialRingsEqPred1128

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034) (l : CoreArithmeticNs134) (c : CoreArithmeticNs2632) (p : IsNormExistsPred66) (e : IsMvpolyPolyDegLtPred4) (v : ArtinGaloisNs1702) (a : IsContExistsPred10) :
    IsConvexMeasureEqPred208 := by
  have val_fld_564 := s.val_fld_564 l e p
  have taylor := s.taylor l
  have val_fld_3266 := s.val_fld_3266 l taylor
  have val_fld_6734 := s.val_fld_6734 l
  have val_fld_2924 := s.val_fld_2924 e s.artin_galois_eq_lem_950
  have val_fld_5686 := s.val_fld_5686 l v s.val_fld_4246
  have uncovered := s.uncovered l v a val_fld_2924 s.val_fld_4246 val_fld_5686
  have val_fld_32 := s.val_fld_32 l v val_fld_3266 val_fld_6734 uncovered
  have primary := s.primary val_fld_6734
  have val_fld_2840 := s.val_fld_2840 l taylor val_fld_3266 primary s.val_fld_2498
  have val_fld_364 := s.val_fld_364 l v val_fld_564 val_fld_32 val_fld_2840
  have val_fld_5866 := s.val_fld_5866 l e
  have val_fld_2656 := s.val_fld_2656 l e val_fld_5866
  have val_fld_590 := s.val_fld_590 l c taylor
  have star := s.star l e v val_fld_2656 val_fld_590
  have components := s.components l e v
  have deep := s.deep l e v val_fld_364 star components
  have val_fld_264 := s.val_fld_264 l e
  have artin_galois_eq_lem_1622 := s.artin_galois_eq_lem_1622 l c e v a val_fld_264
  have between := s.between l c e v deep artin_galois_eq_lem_1622
  have val_fld_4762 := s.val_fld_4762 l e
  have core_arithmetic_eq_lem_23648 := s.core_arithmetic_eq_lem_23648 l e between val_fld_4762
  exact core_arithmetic_eq_lem_23648

end Core
end Arithmetic2.MilnorWood
