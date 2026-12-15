import Proofs.ConvexMeasure.MilnorWoodConvexMeasureLe

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.Count2
open Hyperbolic (Space2 matrixNormSumDef)

def MvpolyPolySubmoduleStruct2 : Prop := ∀ (M ι : Type) [AddCommGroup M] [Module ℂ M] [Fintype ι] (T : ι → Module.End ℂ M)
  (A : Submodule ℂ M), (∀ i j, Commute (T i) (T j)) → (∀ q, (∀ i, T i q = 0) → q = 0) → A.FG →
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, MvPolynomial.eval w P ≠ 0 →
      ∀ q ∈ A, (∑ i, w i • T i) q = 0 → q = 0

def MvpolyPolyCardStruct : Prop := ∀ (R ι : Type) [CommRing R] [Algebra ℂ R] [Fintype ι] (W : ι → R) (H A : Submodule ℂ R)
  (E : ℕ → Submodule ℂ R), (∀ i, ∀ g ∈ H, W i * g ∈ H) → (∀ m i, ∀ g ∈ E m, W i * g ∈ E (m + 1)) →
  (∀ m, ∀ g ∈ H, (∀ i, W i * g ∈ E (m + 1)) → g ∈ E m) → A ≤ H → A.FG →
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, MvPolynomial.eval w P ≠ 0 →
      ∀ g ∈ A, (∑ i, w i • W i) * g ∈ E 1 → g ∈ E 0

def IsMeasurableSumIntegralLtPred : Prop := ∀ (n : ℕ) (G : Space2 (n + 1) → ℝ≥0∞), Measurable G → ∫⁻ z, G z < ⊤ → ∀ᵐ a : Space2 (n + 1),
  ∫⁻ z : Space2 n, G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) * ENNReal.ofReal (1 + matrixNormSumDef z) < ⊤

def IsContLtPred2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (g : X → ℝ≥0∞), U.IsMvpolyPolyAbsNeZeroPred2 →
  ContinuousOn g U.Ω → U.mass_2 g < ⊤ → ∀ᵐ a : Space2 (n + 1),
    (U.slice a).mass_2 (fun x => g x * ENNReal.ofReal (1 + matrixNormSumDef ((U.slice a).p x))) < ⊤

def PolynomialRingsNs12 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (φ : X → ℝ), U.IsMvpolyPolyAbsNeZeroPred2 →
  U.ConvexMeasureAlgebraNs φ → ∃ χ, U.ConvexMeasureAlgebraNs χ ∧ ∀ a g, U.ComplexAnalyticNs154 g → (∀ x ∉ U.Ω, g x = 0) → U.sum_eq_lem_32 a * g ∈ U.matrix_linear_eventually_lem_2 φ → g ∈ U.core_arithmetic_eq_lem_244 χ

def IsMatrixLinearLePred40 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (B : X → ℝ) (m : ℕ),
  U.IsMvpolyPolyAbsNeZeroPred2 → U.MatrixLinearNs220 B → 1 ≤ m → ∀ᵐ a : Space2 (n + 1), dim (U.matrix_linear_eventually_lem_2 (B + ((m + 1 : ℕ) : ℝ) • U.α)) =
    dim (U.matrix_linear_eventually_lem_2 (B + (m : ℝ) • U.α)) + dim ((U.slice a).matrix_linear_eventually_lem_2 (B + (m : ℝ) • (U.slice a).α))

def MatrixLinearStruct260 : Prop := ∀ (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X 0) (φ : X → ℝ), U.IsMvpolyPolyAbsNeZeroPred2 →
  dim (U.matrix_linear_eventually_lem_2 φ) = U.deg_ne_lem

def IsNormEventuallyPred (F : ℂ → ℂ) (ν : ℤ) : Prop := ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖F s‖ ≤ c * ‖s‖ ^ ν

def matrixLinearDef_1330 {X ι : Type} [TopologicalSpace X] (C : MatrixLinearNs626 X 1) (β : ι → Option ℂ) (e : ι → ℕ) (σ : ι → ℂ → X)
    (ν : ι → ℤ) (m : ℤ) : Set (X → ℂ) :=
  {f | C.ComplexAnalyticNs154 f ∧ (∀ x ∉ C.Ω, f x = 0) ∧ ∀ i, IsNormEventuallyPred (f ∘ σ i) (ν i - (β i).elim (m * e i) fun _ => 0)}

def matrixLinearDef_1244 (β : Option ℂ) (e : ℕ) : ℤ := β.elim (-(e + 1)) fun _ => e - 1

def ContExpStruct : Prop := ∀ (X : Type) [TopologicalSpace X] (C : MatrixLinearNs626 X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (φ : X → ℝ), C.IsMvpolyPolyAbsNeZeroPred2 → C.IsConvexMeasurePropPred2 β e σ r → ContinuousOn φ C.Ω →
  (∀ a : Fin k → ℝ, (∀ i, IsLogNormAbsEventuallyPred (σ i) φ (a i)) →
    (C.mass_2 (fun x => ENNReal.ofReal (Real.exp (φ x))) < ⊤ ↔ ∀ i, -1 < a i + matrixLinearDef_1244 (β i) (e i))) ∧
  ∀ (a : Fin k → ℤ) (m : ℕ), (∀ i, IsLogNormAbsEventuallyPred (σ i) φ (a i)) →
    C.matrix_linear_eventually_lem_2 (φ + (m : ℝ) • C.α) = matrixLinearDef_1330 C β e σ (fun i => a i - matrixLinearDef_1244 (β i) (e i)) m

def WittSubspaceNs172 : Prop := ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (t : Module.End ℂ M) (F : ℤ → Submodule ℂ M)
  (ρ : ℕ), Monotone F → (∀ m f, t f ∈ F (m + 1) ↔ f ∈ F m) → (∃ m, F m = ⊥) → (∀ f, ∃ m, f ∈ F m) →
  (∀ m, (F m).FG ∧ Module.finrank ℂ (F (m + 1)) ≤ Module.finrank ℂ (F m) + ρ) →
    ∃ (k : ℕ) (b : Fin k → M) (w : Fin k → ℤ), k ≤ ρ ∧ (∀ i, b i ∈ F (w i)) ∧
      LinearIndependent ℂ (fun z : Fin k × ℕ => (t ^ z.2) (b z.1)) ∧
      ∀ m, F m = Submodule.span ℂ {f | ∃ (i : Fin k) (j : ℕ), w i + j ≤ m ∧ f = (t ^ j) (b i)}

def DiffMatrixDetStruct : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι → ℕ) (ν : ι → ℤ)
  (F : κ → ι → ℂ → ℂ), (∀ i, 0 < e i) → Fintype.card κ = ∑ i, e i →
  (∀ a i, IsNormEventuallyPred (F a i) (ν i) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (F a i) s) →
  (∀ c : κ → ℂ, (∀ i, IsNormEventuallyPred (∑ a, c a • F a i) (ν i + e i)) → c = 0) → ∃ c : ℂ, c ≠ 0 ∧
    Tendsto (fun u : ℂ => (Matrix.of fun a b => ∑ i, ∑ᶠ s ∈ {s : ℂ | s ^ e i = u}, F a i s * F b i s).det /
      u ^ (∑ i, (2 * ν i + e i - 1))) (𝓝[≠] 0) (𝓝 c)

def MvpolyPolySumStruct14 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : MatrixLinearNs626 X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (ν : Fin k → ℤ), C.IsMvpolyPolyAbsNeZeroPred2 → C.IsConvexMeasurePropPred2 β e σ r →
  ∃ (b : Fin C.deg_ne_lem → X → ℂ) (w : Fin C.deg_ne_lem → ℤ), (∀ a, b a ∈ matrixLinearDef_1330 C β e σ ν (w a)) ∧
    (∀ᶠ m : ℕ in atTop, (dim (matrixLinearDef_1330 C β e σ ν m) : ℤ) = ∑ a, (m - w a + 1)) ∧ ∀ c : Fin C.deg_ne_lem → ℂ,
      (∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → (∀ x ∈ C.abs_le_lem_6 ξ, ∑ a, c a * b a x = 0) → c = 0) ∧
      (∀ z : ℂ, MvPolynomial.eval (fun _ => z) C.Δ = 0 →
        (∀ i, β i = some z → IsNormEventuallyPred (∑ a, c a • (b a ∘ σ i)) (ν i + e i)) → c = 0) ∧
      ((∀ i, β i = none → IsNormEventuallyPred (∑ a, c a • fun s => s ^ (w a * e i) * b a (σ i s)) (ν i + e i)) → c = 0)

def SumStruct8 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : MatrixLinearNs626 X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (ν : Fin k → ℤ), C.IsMvpolyPolyAbsNeZeroPred2 → C.IsConvexMeasurePropPred2 β e σ r → ∀ᶠ m : ℕ in atTop,
    2 * (dim (matrixLinearDef_1330 C β e σ ν m) : ℤ) = 2 * (m + 1) * C.deg_ne_lem - ∑ i, (2 * ν i + e i - 1)

def SumStruct160 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : MatrixLinearNs626 X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (B : X → ℝ) (m : ℕ), C.IsMvpolyPolyAbsNeZeroPred2 → C.IsConvexMeasurePropPred2 β e σ r → C.MatrixLinearNs220 B → 1 ≤ m →
    2 * (dim (C.matrix_linear_eventually_lem_2 (B + (m : ℝ) • C.α)) : ℝ) = 2 * m * C.deg_ne_lem + 2 * C.degree_2 B + ∑ i, (matrixLinearDef_1244 (β i) (e i) : ℝ)

def PolynomialRingsNs1178 : Prop := MvpolyPolySubmoduleStruct2 → MvpolyPolyCardStruct

def IsMatrixLinearEqPred106 : Prop := CoreArithmeticNs134 → MvpolyPolyCardStruct → IsConvexMeasureLePred2

def IsMatrixLinearEqPred460 : Prop := CoreArithmeticNs134 → IsConvexMeasureExistsPred4

def IsMatrixLinearEqPred1030 : Prop := CoreArithmeticNs134 → IsMeasurableSumIntegralLtPred → IsContLtPred2

def IsMatrixLinearEqPred298 : Prop := CoreArithmeticNs134 → PolynomialRingsNs12

def IsMatrixLinearEqPred998 : Prop := CoreArithmeticNs134 → ArtinGaloisDefsNs → MvpolyPolyCardStruct → IsConvexMeasureExistsPred4 → IsContLtPred2 → PolynomialRingsNs12 → IsMatrixLinearLePred40

def AbelianHeightsNs224 : Prop := CoreArithmeticNs134 → MatrixLinearStruct260

def IsMatrixLinearEqPred1072 : Prop := CoreArithmeticNs134 → IsMatrixLinearLePred40 → IsAbsEqPred40

def IsMatrixLinearEqPred1912 : Prop := CoreArithmeticNs134 → IsContLtPred2 → IsContExpEventuallyPred

def IsMatrixLinearEqPred796 : Prop := CoreArithmeticNs134 → IsNormExistsPred66 → CombinatoricsGraphNs22

def IsMatrixLinearEqPred676 : Prop := CoreArithmeticNs134 → ContExpStruct

def IsMatrixLinearEqPred716 : Prop := CoreArithmeticNs134 → CombinatoricsGraphNs22 → WittSubspaceNs172 → MvpolyPolySumStruct14

def IsMatrixLinearEqPred1142 : Prop := CoreArithmeticNs134 → DiffMatrixDetStruct → MvpolyPolySumStruct14 → SumStruct8

def IsMatrixLinearEqPred1838 : Prop := CoreArithmeticNs134 → IsMatrixLinearLePred40 → MatrixLinearStruct260 → ContExpStruct → SumStruct8 → SumStruct160

def IsMatrixLinearEqPred692 : Prop := CoreArithmeticNs134 → SumStruct160 → FinrankStruct134

def IsMatrixLinearEqPred1642 : Prop := CoreArithmeticNs134 → ContExpStruct → SumStruct160 → PolynomialRingsNs14

structure WittSubspaceNs1034 : Prop where
  val_fld_2578 : MvpolyPolySubmoduleStruct2
  val_fld_2872 : IsMeasurableSumIntegralLtPred
  core_arithmetic_eq_lem_4028 : WittSubspaceNs172
  val_fld_738 : DiffMatrixDetStruct
  saturation : PolynomialRingsNs1178
  val_fld_2894 : IsMatrixLinearEqPred106
  val_fld_756 : IsMatrixLinearEqPred460
  sumIntegralDef_6 : IsMatrixLinearEqPred1030
  artinGaloisDef_70 : IsMatrixLinearEqPred298
  val_fld_3390 : IsMatrixLinearEqPred998
  pointCount : AbelianHeightsNs224
  val_fld_3290 : IsMatrixLinearEqPred1072
  val_fld_3030 : IsMatrixLinearEqPred1912
  separation : IsMatrixLinearEqPred796
  val_fld_614 : IsMatrixLinearEqPred676
  val_fld_138 : IsMatrixLinearEqPred716
  val_fld_4542 : IsMatrixLinearEqPred1142
  core_arithmetic_eq_lem_3834 : IsMatrixLinearEqPred1838
  val_fld_1850 : IsMatrixLinearEqPred692
  adjunction : IsMatrixLinearEqPred1642

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034) (l : CoreArithmeticNs134) (x : ArtinGaloisDefsNs) (p : IsNormExistsPred66) :
    CoreArithmeticNs2632 := by
  have saturation := s.saturation s.val_fld_2578
  have val_fld_2894 := s.val_fld_2894 l saturation
  have val_fld_756 := s.val_fld_756 l
  have sumIntegralDef_6 := s.sumIntegralDef_6 l s.val_fld_2872
  have artinGaloisDef_70 := s.artinGaloisDef_70 l
  have val_fld_3390 := s.val_fld_3390 l x saturation val_fld_756 sumIntegralDef_6 artinGaloisDef_70
  have pointCount := s.pointCount l
  have val_fld_3290 := s.val_fld_3290 l val_fld_3390
  have val_fld_3030 := s.val_fld_3030 l sumIntegralDef_6
  have separation := s.separation l p
  have val_fld_614 := s.val_fld_614 l
  have val_fld_138 := s.val_fld_138 l separation s.core_arithmetic_eq_lem_4028
  have val_fld_4542 := s.val_fld_4542 l s.val_fld_738 val_fld_138
  have core_arithmetic_eq_lem_3834 := s.core_arithmetic_eq_lem_3834 l val_fld_3390 pointCount val_fld_614 val_fld_4542
  have val_fld_1850 := s.val_fld_1850 l core_arithmetic_eq_lem_3834
  have adjunction := s.adjunction l val_fld_614 core_arithmetic_eq_lem_3834
  exact ⟨val_fld_2894, val_fld_756, val_fld_3290, val_fld_3030, val_fld_1850, adjunction, separation⟩

end Arithmetic2.MilnorWood.Count2
