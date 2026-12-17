import Proofs.Convex.ConvexMeasurableMeasure

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962
open AuxNs5459 (AuxStruct22 aux_sym_1914)

def AuxNs447 : Prop := ∀ n : ℕ, ∃ C : ℝ≥0, ∀ (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1))
  (a : AuxStruct22 (n + 1)) (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ) (m : ℕ), U.mvpolyEvalDef_9 → (U.slice a).Δ ≠ 0 →
  (∀ i, U.aux_sym_8435 (g i)) → 0 ≤ c → 1 ≤ m → ∀ f ∈ (U.slice a).aux_decl_58 ((U.slice a).aux_decl_192 g c m),
    ∃ F ∈ U.aux_decl_58 (U.aux_decl_192 g c (m + 1)), EqOn F f (U.slice a).Ω ∧
      U.aux_sym_127 (fun x => ‖F x‖ₑ ^ 2 * U.aux_decl_192 g c (m + 1) x) ≤
        C * ENNReal.ofReal (1 + aux_sym_1914 a) * (U.slice a).aux_sym_127 fun x => ‖f x‖ₑ ^ 2 * (U.slice a).aux_decl_192 g c m x

def auxDef_8153 : Prop := ∀ n : ℕ, ∃ C : ℝ, ∀ (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n)
  (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ), U.mvpolyEvalDef_9 → (∀ i, U.aux_sym_8435 (g i)) → 0 ≤ c → ∀ x₀ ∈ U.Ω, 0 < aux_sym_273 g x₀ →
    ∃ F ∈ U.aux_decl_58 (U.aux_decl_192 g c (n + 1)), F x₀ = 1 ∧ (∀ x ∈ U.aux_sym_124 (U.p x₀), x ≠ x₀ → F x = 0) ∧
      U.aux_sym_127 (fun x => ‖F x‖ₑ ^ 2 * U.aux_decl_192 g c (n + 1) x) ≤
        ENNReal.ofReal (C * (1 + aux_sym_1914 (U.p x₀)) ^ n * aux_sym_273 g x₀ ^ (-c))

def aux_decl_562 {d : ℕ} (E : ℕ → AuxNs1691 (d + 2)) : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X]
  (U : aux_sym_2191 X (n + 1)) (y : X → AuxStruct22 (d + 2)) (L : X → ℝ) (c : ℝ), U.auxDef_10289 → U.continuousDef_25 y → U.AuxNs179 L → 0 < c →
  (∃ᶠ j in atTop, c * (E j).deg ≤ dim ((U.pull ((E j).proj y)).aux_decl_379 (L ∘ (E j).proj y))) →
    ∃ᶠ l in aux_sym_51 n, (U.aux_sym_215 l).aux_sym_327 (aux_sym_18 y) ≤ 2 * (U.aux_sym_215 l).aux_sym_327 L

def AuxNs5811 : Prop := ∀ d : ℕ, ∃ E : ℕ → AuxNs1691 (d + 2), aux_decl_562 E

variable {X : Type} [TopologicalSpace X] {n d : ℕ}

def aux_sym_2191.aux_sym_113 (U : aux_sym_2191 X n) (y : X → AuxStruct22 d) (κ : X → ℝ) (v : ℤ × ℤ × ℤ) : X → ℝ :=
  (v.1 : ℝ) • U.α + (v.2.1 : ℝ) • aux_sym_18 y + (v.2.2 : ℝ) • κ

structure aux_sym_2191.AuxNs3658 (U : aux_sym_2191 X n) (y : X → AuxStruct22 d) (κ : X → ℝ) : Prop where
  free : ∃ c : ℕ, U.AuxNs670 (κ + (c : ℝ) • U.α)
  finite : ∀ ε > (0 : ℝ), U.aux_sym_127 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * aux_sym_153 y x))) < ⊤
  bounded : ∀ (v : ℤ × ℤ × ℤ) (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.AuxNs151 π e → continuousDef_19 y π →
    (U.pull π).aux_decl_76 (U.aux_sym_113 y κ v ∘ π) ⊆ (U.pull π).aux_decl_379 ((κ + U.aux_sym_113 y κ v) ∘ π)
  exact : ∃ c : ℕ, ∀ (v : ℤ × ℤ × ℤ) (k r : ℕ) (σ : Fin r → X → ℂ), 0 < k → (∀ i, σ i ∈ U.aux_decl_379 ((k : ℝ) • U.aux_sym_113 y κ v)) →
    ∃ C : ℝ, ∀ x₀ ∈ U.Ω, ∃ f, U.aux_sym_8435 f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (U.aux_sym_113 y κ v x + c * U.α x)) ∧
      aux_sym_273 σ x₀ ^ (k : ℝ)⁻¹ * Real.exp (c * U.α x₀) ≤ ‖f x₀‖ ^ 2

def AuxNs80 : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (y : X → AuxStruct22 (d + 2))
  (κ : X → ℝ) (b : Fin (n + 1) → Fin (d + 2)), U.auxDef_10289 → IsOpen U.Ω → U.continuousDef_25 y →
    U.Indep (fun i x => y x (b i)) 1 → U.AuxNs3658 y κ → ∀ ε > (0 : ℝ), U.aux_sym_7037 (κ - aux_sym_18 y + ε • U.α)

structure AuxStruct341 : Prop where
  aux_sym_3547 : AuxNs5459.matrixComplexAnalyticDef_2
  green : AuxNs5459.integralComplexDistDef
  aux_sym_4241 : AuxNs5459.AuxNs2591
  aux_sym_10536 : AuxNs5459.auxDef_10703
  aux_sym_3757 : AuxNs5459.AuxNs1989
  basic : AuxNs5459.integralComplexNormDef_6
  weak : AuxNs5459.integralComplexNormDef
  aux_sym_4088 : AuxNs5459.measureIntegralComplexDef_2

structure AuxNs263 : Prop where
  aux_sym_6007 : AuxStruct341
  aux_sym_8886 : mvpolyComplexDerivDef_4
  mass : AuxNs1467
  cover : AuxNs6112
  slice : auxDef_13762
  line : auxDef_10499
  aux_sym_4003 : integralComplexDerivDef_13
  aux_sym_11016 : mvpolyPolyComplexDef_9
  bernstein : mvpolyComplexDistDef
  pointwise : mvpolyEvalDef_2
  fld_1041 : submoduleComplexDef_27
  change : auxDef_12298
  fld_1417 : complexDef_607
  aux_sym_3263 : auxDef_12150
  aux_sym_1207 : complexOptionDef_16
  fld_1389 : integralMvpolyComplexDef
  degree : aux_decl_653
  aux_sym_5969 : submoduleComplexDef_8

end aux_sym_5167.aux_sym_7962
