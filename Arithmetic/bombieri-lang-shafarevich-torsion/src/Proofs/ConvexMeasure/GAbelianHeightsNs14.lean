import Mathlib

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type} [MeasurableSpace Y]
abbrev AbelianHeightsNs14 (ι : Type) := Matrix ι ι ℝ
instance : MeasurableSpace (AbelianHeightsNs14 ι) := borel _
instance : BorelSpace (AbelianHeightsNs14 ι) := ⟨rfl⟩
def PolynomialRingsNs64 (w : ι → ℝ) (A : AbelianHeightsNs14 ι) : Prop := IsUnit A ∧ ∀ i j, A i j ≠ 0 → w i = w j
def CoreArithmeticNs3500 (w : ι → ℝ) (X : AbelianHeightsNs14 ι) : Prop := ∀ i j, X i j ≠ 0 → w j < w i
def matrixLinearDef_462 (w : ι → ℝ) (t : ℝ) : AbelianHeightsNs14 ι := Matrix.diagonal fun i => Real.exp (t * w i)
def IsAbsPropPred42 (T : Y → Y) (A : Y → AbelianHeightsNs14 ι) : ℕ → Y → AbelianHeightsNs14 ι
  | 0, _ => 1
  | n + 1, y => A (T^[n] y) * IsAbsPropPred42 T A n y
def ArtinGaloisNs60 (P : Measure Y) (T : Y → Y) (w : ι → ℝ) (A : Y → AbelianHeightsNs14 ι) : Prop :=
  Measurable A ∧ (∀ᵐ y ∂P, PolynomialRingsNs64 w (A y)) ∧ ∀ ε > (0 : ℝ), ∃ C : Y → ℝ, Measurable C ∧ ∀ᵐ y ∂P, ∀ n : ℕ,
    ‖matrixLinearDef_462 w (-n) * IsAbsPropPred42 T A n y‖ + ‖(IsAbsPropPred42 T A n y)⁻¹ * matrixLinearDef_462 w n‖ ≤ C y * C (T^[n] y) * Real.exp (ε * n)
def IsIntegrableSubmoduleLogEqPred (P : Measure Y) (A : Y → AbelianHeightsNs14 ι) : Prop := Integrable (fun y => Real.log (1 + ‖A y‖ + ‖(A y)⁻¹‖)) P
def IsMeasurableSubmoduleEqPred {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Y → Submodule ℝ F) : Prop := ∀ c, Measurable fun y => infDist c (v y : Set F)

def IsMatrixLinearExistsPred482 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y)
  (w : ι → ℝ) (A : Y → AbelianHeightsNs14 ι) (v : Y → Submodule ℝ (ι → ℝ)), MeasurePreserving T P P → ArtinGaloisNs60 P T w A → IsMeasurableSubmoduleEqPred v →
    (∀ᵐ y ∂P, v (T y) ≤ (v y).map (A y).mulVecLin) → ∀ᵐ y ∂P, (v y).map (A y).mulVecLin = v (T y) ∧ ∀ t, (v y).map (matrixLinearDef_462 w t).mulVecLin = v y
def MeasurableCompactStruct : Prop := ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (P : Measure Y) [IsFiniteMeasure P] (F : Y → ℕ → ℝ) (G : Set Y),
  Measurable F → (∀ᵐ y ∂P, y ∈ G) → ∀ η > (0 : ENNReal), ∃ K ⊆ G, MeasurableSet K ∧ P Kᶜ ≤ η ∧ IsCompact (F '' K)
def IsFinrankLePred12 : Prop := ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (Y : Type) [MeasurableSpace Y]
  (f : ℕ → Y → F →ₗ[ℝ] ℝ), (∀ i c, Measurable fun y => f i y c) → IsMeasurableSubmoduleEqPred fun y => ⨅ i, LinearMap.ker (f i y)
def CoreArithmeticNs1416 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y)
  (w : ι → ℝ) (A : Y → AbelianHeightsNs14 ι), Ergodic T P → ArtinGaloisNs60 P T w A →
    (Integrable (fun y => Real.log (1 + ‖A y‖)) P ∨ Integrable (fun y => Real.log (1 + ‖(A y)⁻¹‖)) P) → IsIntegrableSubmoduleLogEqPred P A

def IsAbsPropPred2 (T : Y ≃ᵐ Y) (A : Y → AbelianHeightsNs14 ι) : ℤ → Y → AbelianHeightsNs14 ι
  | .ofNat n, y => IsAbsPropPred42 T A n y
  | .negSucc n, y => (IsAbsPropPred42 T A (n + 1) (T.symm^[n + 1] y))⁻¹
def core_arithmetic_eq_of_matrix_lem_184 (T : Y ≃ᵐ Y) : ℤ → Y → Y
  | .ofNat n => T^[n]
  | .negSucc n => T.symm^[n + 1]
def PolynomialRingsNs712 (T : Y ≃ᵐ Y) (A : Y → AbelianHeightsNs14 ι) (χ : ℝ) (y : Y) (v : ι → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℤ, ‖(IsAbsPropPred2 T A n y).mulVec v‖ ≤ C * Real.exp (χ * n + ε * |(n : ℝ)|)
def TensorLiouvilleNs46 (P : Measure Y) (T : Y ≃ᵐ Y) (A : Y → AbelianHeightsNs14 ι) : Prop := Ergodic T P ∧ Measurable A ∧ (∀ y, IsUnit (A y)) ∧ IsIntegrableSubmoduleLogEqPred P A
def ConvexMeasureNs1308 (P : Measure Y) (T : Y ≃ᵐ Y) (A : Y → AbelianHeightsNs14 ι) (w : ι → ℝ) (Z : Y → AbelianHeightsNs14 ι) : Prop :=
  Measurable Z ∧ ∀ᵐ y ∂P, IsUnit (Z y) ∧ PolynomialRingsNs64 w ((Z (T y))⁻¹ * A y * Z y) ∧ ∀ i, PolynomialRingsNs712 T A (w i) y fun j => Z y j i
def Sub (P : Measure Y) (T : Y → Y) (a : ℕ → Y → ℝ) (χ : ℝ) : Prop := (∀ n, Measurable (a n) ∧ Integrable (a n) P) ∧ (∀ y, a 0 y = 0) ∧
  (∀ k n y, a (k + n) y ≤ a k y + a n (T^[k] y)) ∧ Tendsto (fun n : ℕ => (∫ y, a n y ∂P) / n) atTop (𝓝 χ)
def MeasurableStruct10 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → AbelianHeightsNs14 ι), TensorLiouvilleNs46 P T A → ∃ w Z, ConvexMeasureNs1308 P T A w Z
def IsAbsExistsPred292 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (T : Y ≃ᵐ Y) (A : Y → AbelianHeightsNs14 ι), (∀ y, IsUnit (A y)) →
  (∀ k n y, core_arithmetic_eq_of_matrix_lem_184 T (k + n) y = core_arithmetic_eq_of_matrix_lem_184 T n (core_arithmetic_eq_of_matrix_lem_184 T k y) ∧ IsAbsPropPred2 T A (k + n) y = IsAbsPropPred2 T A n (core_arithmetic_eq_of_matrix_lem_184 T k y) * IsAbsPropPred2 T A k y ∧ IsUnit (IsAbsPropPred2 T A n y)) ∧
  (Measurable A → ∀ n, Measurable (IsAbsPropPred2 T A n) ∧ Measurable fun y => (A y)⁻¹)
def IntegrableMeasurableTendstoStruct : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) (f : Y → ℝ), Ergodic T P → Measurable f →
  Integrable f P → ∀ᵐ y ∂P, Tendsto (fun n : ℕ => birkhoffSum T f n y / n) atTop (𝓝 (∫ y, f y ∂P))
def IntegrableMeasurableAbsStruct : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (f : Y → ℝ), Ergodic T P → Measurable f →
  Integrable (fun y => f (T y) - f y) P → ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℤ, |f (core_arithmetic_eq_of_matrix_lem_184 T n y)| ≤ C + ε * |(n : ℝ)|
def MeasurableStruct8 : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) a χ, Ergodic T P → Sub P T a χ →
  ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℕ, a n y ≤ C + (χ + ε) * n
def MeasurableAbsStruct : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) a χ, MeasurePreserving T P P → Sub P T a χ →
  0 < χ → P {y | ∃ᶠ n in atTop, ∀ k ≤ n, a (n - k) (T^[k] y) ≤ a n y} ≠ 0
def FinrankMeasurableSubmoduleStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ p : Submodule ℝ (ι → ℝ) → AbelianHeightsNs14 ι,
  (∀ v, (p v).transpose = p v ∧ p v * p v = p v ∧ LinearMap.range (p v).mulVecLin = v ∧ (p v).trace = Module.finrank ℝ v) ∧
  (∀ (Y : Type) [MeasurableSpace Y] (v : Y → Submodule ℝ (ι → ℝ)), IsMeasurableSubmoduleEqPred v ↔ Measurable fun y => p (v y)) ∧
  ∃ c : ℝ, ∀ (g : AbelianHeightsNs14 ι) v v', IsUnit g → ‖p (v.map g.mulVecLin) - p (v'.map g.mulVecLin)‖ ≤ c * ‖g‖ * ‖g⁻¹‖ * ‖p v - p v'‖
def MeasurableSubmoduleNormStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (B : ℕ → Y → AbelianHeightsNs14 ι) (v : Y → Submodule ℝ (ι → ℝ)),
  (∀ k, Measurable (B k)) → (∀ y u, u ∈ v y ↔ Summable fun k => ‖(B k y).mulVec u‖ ^ 2) → IsMeasurableSubmoduleEqPred v
def FinrankMeasurableSubmoduleStruct2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
  (T : Y ≃ᵐ Y) (A : Y → AbelianHeightsNs14 ι), TensorLiouvilleNs46 P T A → ∃ (χ : ℝ) (k : ℕ) (v : Y → Submodule ℝ (ι → ℝ)), 0 < k ∧ IsMeasurableSubmoduleEqPred v ∧ ∀ᵐ y ∂P, Module.finrank ℝ (v y) = k ∧
    (v y).map (A y).mulVecLin = v (T y) ∧ (∀ u ∈ v y, PolynomialRingsNs712 T A χ y u) ∧ ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℕ, ‖(IsAbsPropPred2 T A (-n) y)⁻¹‖ ≤ C * Real.exp ((χ + ε) * n)
def IsMvpolyPolyTotDegExistsPred28 : Prop := ∀ (k l : ℕ) (Y : Type) [MeasurableSpace Y] (v : Y → Submodule ℝ (Fin k ⊕ Fin l → ℝ)), IsMeasurableSubmoduleEqPred v →
  ∃ (M : Y → AbelianHeightsNs14 (Fin k ⊕ Fin l)) (c : ℝ), Measurable M ∧ ∀ y, IsUnit (M y) ∧ ‖M y‖ + ‖(M y)⁻¹‖ ≤ c ∧
    (Module.finrank ℝ (v y) = k → ∀ u, (M y).mulVec u ∈ v y ↔ ∀ i, u (.inr i) = 0)
def MeasurableExpNormStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → AbelianHeightsNs14 ι) (χ : ℝ), TensorLiouvilleNs46 P T A → (∀ᵐ y ∂P, ∀ u, PolynomialRingsNs712 T A χ y u) →
    ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ k n : ℤ, ‖IsAbsPropPred2 T A n (core_arithmetic_eq_of_matrix_lem_184 T k y)‖ ≤ C * Real.exp (χ * n + ε * (|(n : ℝ)| + |(k : ℝ)|))
def IsMeasurableExistsPred : Prop := ∀ (k l : ℕ) (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (A : Y → AbelianHeightsNs14 (Fin k ⊕ Fin l))
  (χ : ℝ) w Z, TensorLiouvilleNs46 P T A → (∀ y, (A y).toBlocks₂₁ = 0) → TensorLiouvilleNs46 P T (fun y => (A y).toBlocks₁₁) → TensorLiouvilleNs46 P T (fun y => (A y).toBlocks₂₂) →
    (∀ᵐ y ∂P, ∀ u, PolynomialRingsNs712 T (fun y => (A y).toBlocks₁₁) χ y u) → ConvexMeasureNs1308 P T (fun y => (A y).toBlocks₂₂) w Z → (∀ i, w i ≤ χ) →
    ∃ Z', ConvexMeasureNs1308 P T A (Sum.elim (fun _ => χ) w) Z'
def IsConvexMeasureEqPred30 : Prop := IsAbsExistsPred292 → FinrankMeasurableSubmoduleStruct2 → IsMvpolyPolyTotDegExistsPred28 → IsMeasurableExistsPred → MeasurableStruct10
def MeasurableStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → AbelianHeightsNs14 ι) w Z, MeasurePreserving T P P → Measurable A → (∀ y, IsUnit (A y)) → ConvexMeasureNs1308 P T A w Z →
    ArtinGaloisNs60 P T w (fun y => (Z (T y))⁻¹ * A y * Z y) ∧ ∀ᵐ y ∂P, ∀ χ u, PolynomialRingsNs712 T A χ y ((Z y).mulVec u) ↔ ∀ i, u i ≠ 0 → w i = χ

end PolynomialRingsNs2250.G
