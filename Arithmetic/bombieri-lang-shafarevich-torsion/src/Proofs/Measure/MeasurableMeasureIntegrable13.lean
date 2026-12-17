import Mathlib

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type} [MeasurableSpace Y]
abbrev AuxNs196 (ι : Type) := Matrix ι ι ℝ
instance : MeasurableSpace (AuxNs196 ι) := borel _
instance : BorelSpace (AuxNs196 ι) := ⟨rfl⟩
def aux_sym_235 (w : ι → ℝ) (A : AuxNs196 ι) : Prop := IsUnit A ∧ ∀ i j, A i j ≠ 0 → w i = w j
def aux_sym_9554 (w : ι → ℝ) (X : AuxNs196 ι) : Prop := ∀ i j, X i j ≠ 0 → w j < w i
def auxDef_4147 (w : ι → ℝ) (t : ℝ) : AuxNs196 ι := Matrix.diagonal fun i => Real.exp (t * w i)
def aux_sym_7843 (T : Y → Y) (A : Y → AuxNs196 ι) : ℕ → Y → AuxNs196 ι
  | 0, _ => 1
  | n + 1, y => A (T^[n] y) * aux_sym_7843 T A n y
def AuxNs296 (P : Measure Y) (T : Y → Y) (w : ι → ℝ) (A : Y → AuxNs196 ι) : Prop :=
  Measurable A ∧ (∀ᵐ y ∂P, aux_sym_235 w (A y)) ∧ ∀ ε > (0 : ℝ), ∃ C : Y → ℝ, Measurable C ∧ ∀ᵐ y ∂P, ∀ n : ℕ,
    ‖auxDef_4147 w (-n) * aux_sym_7843 T A n y‖ + ‖(aux_sym_7843 T A n y)⁻¹ * auxDef_4147 w n‖ ≤ C y * C (T^[n] y) * Real.exp (ε * n)
def auxDef_14007 (P : Measure Y) (A : Y → AuxNs196 ι) : Prop := Integrable (fun y => Real.log (1 + ‖A y‖ + ‖(A y)⁻¹‖)) P
def measurableSubmoduleNormDef {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Y → Submodule ℝ F) : Prop := ∀ c, Measurable fun y => infDist c (v y : Set F)

def auxDef_10987 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y)
  (w : ι → ℝ) (A : Y → AuxNs196 ι) (v : Y → Submodule ℝ (ι → ℝ)), MeasurePreserving T P P → AuxNs296 P T w A → measurableSubmoduleNormDef v →
    (∀ᵐ y ∂P, v (T y) ≤ (v y).map (A y).mulVecLin) → ∀ᵐ y ∂P, (v y).map (A y).mulVecLin = v (T y) ∧ ∀ t, (v y).map (auxDef_4147 w t).mulVecLin = v y
def measurableMeasureCompactDef : Prop := ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (P : Measure Y) [IsFiniteMeasure P] (F : Y → ℕ → ℝ) (G : Set Y),
  Measurable F → (∀ᵐ y ∂P, y ∈ G) → ∀ η > (0 : ENNReal), ∃ K ⊆ G, MeasurableSet K ∧ P Kᶜ ≤ η ∧ IsCompact (F '' K)
def auxDef_3462 : Prop := ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (Y : Type) [MeasurableSpace Y]
  (f : ℕ → Y → F →ₗ[ℝ] ℝ), (∀ i c, Measurable fun y => f i y c) → measurableSubmoduleNormDef fun y => ⨅ i, LinearMap.ker (f i y)
def AuxNs2474 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y)
  (w : ι → ℝ) (A : Y → AuxNs196 ι), Ergodic T P → AuxNs296 P T w A →
    (Integrable (fun y => Real.log (1 + ‖A y‖)) P ∨ Integrable (fun y => Real.log (1 + ‖(A y)⁻¹‖)) P) → auxDef_14007 P A

def aux_sym_364 (T : Y ≃ᵐ Y) (A : Y → AuxNs196 ι) : ℤ → Y → AuxNs196 ι
  | .ofNat n, y => aux_sym_7843 T A n y
  | .negSucc n, y => (aux_sym_7843 T A (n + 1) (T.symm^[n + 1] y))⁻¹
def aux_sym_2279 (T : Y ≃ᵐ Y) : ℤ → Y → Y
  | .ofNat n => T^[n]
  | .negSucc n => T.symm^[n + 1]
def AuxStruct114 (T : Y ≃ᵐ Y) (A : Y → AuxNs196 ι) (χ : ℝ) (y : Y) (v : ι → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℤ, ‖(aux_sym_364 T A n y).mulVec v‖ ≤ C * Real.exp (χ * n + ε * |(n : ℝ)|)
def AuxNs1298 (P : Measure Y) (T : Y ≃ᵐ Y) (A : Y → AuxNs196 ι) : Prop := Ergodic T P ∧ Measurable A ∧ (∀ y, IsUnit (A y)) ∧ auxDef_14007 P A
def AuxNs4126 (P : Measure Y) (T : Y ≃ᵐ Y) (A : Y → AuxNs196 ι) (w : ι → ℝ) (Z : Y → AuxNs196 ι) : Prop :=
  Measurable Z ∧ ∀ᵐ y ∂P, IsUnit (Z y) ∧ aux_sym_235 w ((Z (T y))⁻¹ * A y * Z y) ∧ ∀ i, AuxStruct114 T A (w i) y fun j => Z y j i
def Sub (P : Measure Y) (T : Y → Y) (a : ℕ → Y → ℝ) (χ : ℝ) : Prop := (∀ n, Measurable (a n) ∧ Integrable (a n) P) ∧ (∀ y, a 0 y = 0) ∧
  (∀ k n y, a (k + n) y ≤ a k y + a n (T^[k] y)) ∧ Tendsto (fun n : ℕ => (∫ y, a n y ∂P) / n) atTop (𝓝 χ)
def measurableMeasureDef_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → AuxNs196 ι), AuxNs1298 P T A → ∃ w Z, AuxNs4126 P T A w Z
def auxDef_10673 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (T : Y ≃ᵐ Y) (A : Y → AuxNs196 ι), (∀ y, IsUnit (A y)) →
  (∀ k n y, aux_sym_2279 T (k + n) y = aux_sym_2279 T n (aux_sym_2279 T k y) ∧ aux_sym_364 T A (k + n) y = aux_sym_364 T A n (aux_sym_2279 T k y) * aux_sym_364 T A k y ∧ IsUnit (aux_sym_364 T A n y)) ∧
  (Measurable A → ∀ n, Measurable (aux_sym_364 T A n) ∧ Measurable fun y => (A y)⁻¹)
def measurableMeasureIntegrableDef_3 : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) (f : Y → ℝ), Ergodic T P → Measurable f →
  Integrable f P → ∀ᵐ y ∂P, Tendsto (fun n : ℕ => birkhoffSum T f n y / n) atTop (𝓝 (∫ y, f y ∂P))
def measurableMeasureIntegrableDef : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (f : Y → ℝ), Ergodic T P → Measurable f →
  Integrable (fun y => f (T y) - f y) P → ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℤ, |f (aux_sym_2279 T n y)| ≤ C + ε * |(n : ℝ)|
def measurableMeasureDef : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) a χ, Ergodic T P → Sub P T a χ →
  ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℕ, a n y ≤ C + (χ + ε) * n
def auxDef_3463 : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) a χ, MeasurePreserving T P P → Sub P T a χ →
  0 < χ → P {y | ∃ᶠ n in atTop, ∀ k ≤ n, a (n - k) (T^[k] y) ≤ a n y} ≠ 0
def auxDef_3720 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ p : Submodule ℝ (ι → ℝ) → AuxNs196 ι,
  (∀ v, (p v).transpose = p v ∧ p v * p v = p v ∧ LinearMap.range (p v).mulVecLin = v ∧ (p v).trace = Module.finrank ℝ v) ∧
  (∀ (Y : Type) [MeasurableSpace Y] (v : Y → Submodule ℝ (ι → ℝ)), measurableSubmoduleNormDef v ↔ Measurable fun y => p (v y)) ∧
  ∃ c : ℝ, ∀ (g : AuxNs196 ι) v v', IsUnit g → ‖p (v.map g.mulVecLin) - p (v'.map g.mulVecLin)‖ ≤ c * ‖g‖ * ‖g⁻¹‖ * ‖p v - p v'‖
def measurableMatrixSubmoduleDef : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (B : ℕ → Y → AuxNs196 ι) (v : Y → Submodule ℝ (ι → ℝ)),
  (∀ k, Measurable (B k)) → (∀ y u, u ∈ v y ↔ Summable fun k => ‖(B k y).mulVec u‖ ^ 2) → measurableSubmoduleNormDef v
def measurableMeasureFinrankDef : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
  (T : Y ≃ᵐ Y) (A : Y → AuxNs196 ι), AuxNs1298 P T A → ∃ (χ : ℝ) (k : ℕ) (v : Y → Submodule ℝ (ι → ℝ)), 0 < k ∧ measurableSubmoduleNormDef v ∧ ∀ᵐ y ∂P, Module.finrank ℝ (v y) = k ∧
    (v y).map (A y).mulVecLin = v (T y) ∧ (∀ u ∈ v y, AuxStruct114 T A χ y u) ∧ ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℕ, ‖(aux_sym_364 T A (-n) y)⁻¹‖ ≤ C * Real.exp ((χ + ε) * n)
def auxDef_9597 : Prop := ∀ (k l : ℕ) (Y : Type) [MeasurableSpace Y] (v : Y → Submodule ℝ (Fin k ⊕ Fin l → ℝ)), measurableSubmoduleNormDef v →
  ∃ (M : Y → AuxNs196 (Fin k ⊕ Fin l)) (c : ℝ), Measurable M ∧ ∀ y, IsUnit (M y) ∧ ‖M y‖ + ‖(M y)⁻¹‖ ≤ c ∧
    (Module.finrank ℝ (v y) = k → ∀ u, (M y).mulVec u ∈ v y ↔ ∀ i, u (.inr i) = 0)
def aux_sym_7009 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → AuxNs196 ι) (χ : ℝ), AuxNs1298 P T A → (∀ᵐ y ∂P, ∀ u, AuxStruct114 T A χ y u) →
    ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ k n : ℤ, ‖aux_sym_364 T A n (aux_sym_2279 T k y)‖ ≤ C * Real.exp (χ * n + ε * (|(n : ℝ)| + |(k : ℝ)|))
def auxDef_1078 : Prop := ∀ (k l : ℕ) (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (A : Y → AuxNs196 (Fin k ⊕ Fin l))
  (χ : ℝ) w Z, AuxNs1298 P T A → (∀ y, (A y).toBlocks₂₁ = 0) → AuxNs1298 P T (fun y => (A y).toBlocks₁₁) → AuxNs1298 P T (fun y => (A y).toBlocks₂₂) →
    (∀ᵐ y ∂P, ∀ u, AuxStruct114 T (fun y => (A y).toBlocks₁₁) χ y u) → AuxNs4126 P T (fun y => (A y).toBlocks₂₂) w Z → (∀ i, w i ≤ χ) →
    ∃ Z', AuxNs4126 P T A (Sum.elim (fun _ => χ) w) Z'
def auxDef_1955 : Prop := auxDef_10673 → measurableMeasureFinrankDef → auxDef_9597 → auxDef_1078 → measurableMeasureDef_2
def measurableMeasureMatrixDef : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → AuxNs196 ι) w Z, MeasurePreserving T P P → Measurable A → (∀ y, IsUnit (A y)) → AuxNs4126 P T A w Z →
    AuxNs296 P T w (fun y => (Z (T y))⁻¹ * A y * Z y) ∧ ∀ᵐ y ∂P, ∀ χ u, AuxStruct114 T A χ y ((Z y).mulVec u) ↔ ∀ i, u i ≠ 0 → w i = χ

end aux_sym_10601.G
