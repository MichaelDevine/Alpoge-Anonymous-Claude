import Proofs.CoreArithmetic.OrderCoreArithmetic2782
import Proofs.ConvexMeasure.HyperbolicMatrixNormSum

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic2.MilnorWood.Order
open Hyperbolic (Space2)

def derivDef_38 (w : ℂ → ℝ) (t : ℂ) : ℝ := fderiv ℝ (fderiv ℝ w) t 1 1 + fderiv ℝ (fderiv ℝ w) t I I

def derivDef_116 (a : ℂ → ℂ →L[ℝ] ℝ) (t : ℂ) : ℝ := fderiv ℝ a t 1 I - fderiv ℝ a t I 1

variable {ι : Type}

def ComplexAnalyticStruct8 (O : Set ℂ) (f : ι → ℂ → ℂ) : Prop := IsOpen O ∧ (∀ i, DifferentiableOn ℂ (f i) O) ∧
  ∀ t ∈ O, ∃ M : ℝ, ∀ᶠ w in 𝓝 t, ∀ A : Finset ι, ∑ i ∈ A, ‖f i w‖ ^ 2 ≤ M

def normSumDef_10 (f : ι → ℂ → ℂ) (t : ℂ) : ℝ := ∑' i, ‖f i t‖ ^ 2

def normDef_24 (f : ι → ℂ → ℂ) (t : ℂ) (i : ι) : ℝ := ‖f i t‖ ^ 2 / normSumDef_10 f t

def integrable_integral_eq_of_tendsto_lem (κ : ι → ℝ) (p : ℂ → ι → ℝ) (t : ℂ) : ℝ := ∑' i, κ i * p t i

def derivSumDef (o : ι → ι → ℝ) (p : ℂ → ι → ℝ) (t : ℂ) : ℂ →L[ℝ] ℝ := fderiv ℝ (fun w => ∑' i, ∑' j, o i j * p t i * p w j) t

def DiffOnDiffNormStruct : Prop := ∀ (ι : Type) (O : Set ℂ) (f : ι → ℂ → ℂ), ComplexAnalyticStruct8 O f →
  ∃ Φ : ℂ → lp (fun _ : ι => ℂ) 2, DifferentiableOn ℂ Φ O ∧ ∀ t ∈ O, (∀ i, Φ t i = f i t) ∧ ‖Φ t‖ ^ 2 = normSumDef_10 f t

def DerivLogNormStruct : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (Φ : ℂ → H) (t : ℂ),
  AnalyticAt ℂ Φ t → Φ t ≠ 0 → ContDiffAt ℝ 2 (fun w => Real.log (‖Φ w‖ ^ 2)) t ∧
    derivDef_38 (fun w => Real.log (‖Φ w‖ ^ 2)) t * ‖Φ t‖ ^ 2 =
      4 * ‖deriv Φ t - (inner ℂ (Φ t) (deriv Φ t) / (‖Φ t‖ ^ 2 : ℝ)) • Φ t‖ ^ 2

def HasSumDerivLogStruct : Prop := ∀ (ι : Type) (O : Set ℂ) (f : ι → ℂ → ℂ), ComplexAnalyticStruct8 O f → (∀ t ∈ O, ∃ i, f i t ≠ 0) →
  ContDiffOn ℝ 2 (fun t => Real.log (normSumDef_10 f t)) O ∧ ∃ P : ℂ → lp (fun _ : ι => ℝ) 1, ContDiffOn ℝ 2 P O ∧ ∀ t ∈ O,
    (∀ i, P t i = normDef_24 f t i) ∧ HasSum (normDef_24 f t) 1 ∧ ∀ A : Finset ι,
      (∑ i ∈ A, ‖(⟨fderiv ℝ P t 1 i, fderiv ℝ P t I i⟩ : ℂ)‖) ^ 2 ≤ derivDef_38 (fun t => Real.log (normSumDef_10 f t)) t

def HasSumNormAbsStruct : Prop := ∀ (ι : Type) (o : ι → ι → ℝ) (v : ι → ℂ) (M l : ℝ), (∀ i j, |o i j| ≤ M) →
  IsNormAbsSumEqZeroPred o → (∀ A : Finset ι, (∑ i ∈ A, ‖v i‖) ^ 2 ≤ l) → HasSum v 0 →
    4 * Real.pi * |∑' i, ∑' j, o i j * (v i).re * (v j).im| ≤ l

def HasSumLogNormStruct : Prop := ∀ (ι : Type) (O : Set ℂ) (f : ι → ℂ → ℂ), ComplexAnalyticStruct8 O f → (∀ t ∈ O, ∃ i, f i t ≠ 0) →
  ContDiffOn ℝ 2 (fun t => Real.log (normSumDef_10 f t)) O ∧ (∀ t ∈ O, HasSum (normDef_24 f t) 1) ∧
  (∀ (κ : ι → ℝ) (M : ℝ), (∀ i, |κ i| ≤ M) → ContDiffOn ℝ 2 (integrable_integral_eq_of_tendsto_lem κ (normDef_24 f)) O) ∧
  ∀ o : ι → ι → ℝ, (∀ i j, |o i j| ≤ 1) → ContDiffOn ℝ 1 (derivSumDef o (normDef_24 f)) O ∧ ∀ t ∈ O,
    ‖derivSumDef o (normDef_24 f) t‖ ^ 2 ≤ derivDef_38 (fun t => Real.log (normSumDef_10 f t)) t ∧
    (∀ (κ : ι → ℝ) (M : ℝ), (∀ i, |κ i| ≤ M) →
      derivSumDef (fun i j => o i j + κ j - κ i) (normDef_24 f) t = derivSumDef o (normDef_24 f) t + fderiv ℝ (integrable_integral_eq_of_tendsto_lem κ (normDef_24 f)) t) ∧
    ((∀ i j, o i j = -o j i) → IsNormAbsSumEqZeroPred o →
      2 * Real.pi * |derivDef_116 (derivSumDef o (normDef_24 f)) t| ≤ derivDef_38 (fun t => Real.log (normSumDef_10 f t)) t)

def convexMeasureDef_32 (β : Option ℂ) (r θ : ℝ) : ℂ := β.elim (circleMap 0 r θ)⁻¹ fun b => circleMap b r θ

def core_arithmetic_prop_lem_648 (Φ : ℂ → ℂ → ℝ) (β : Option ℂ) (r : ℝ) : ℝ := ∫ θ in (0 : ℝ)..2 * Real.pi, Φ (convexMeasureDef_32 β r θ) (deriv (convexMeasureDef_32 β r) θ)

def IsIntegrableNormSumNePred : Prop := ∀ (S : Finset ℂ) (a : ℂ → ℂ →L[ℝ] ℝ) (r : Option ℂ → ℝ), ContDiffOn ℝ 1 a (↑S)ᶜ → (∀ β, 0 < r β) →
  (∀ b ∈ S, ‖b‖ + r b < (r none)⁻¹ ∧ ∀ b' ∈ S, b' ≠ b → r b + r b' < ‖b' - b‖) →
    IntegrableOn (derivDef_116 a) (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) ∧
    ∫ t in ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), derivDef_116 a t = -∑ β ∈ S.insertNone, core_arithmetic_prop_lem_648 (fun t => a t) β (r β)

def IsDerivLogFrequentlyPred : Prop := ∀ (S : Finset ℂ) (w : ℂ → ℝ) (β : Option ℂ) (α C ε : ℝ), ContDiffOn ℝ 1 w (↑S)ᶜ → 0 < ε →
  (∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, w (convexMeasureDef_32 β r θ) ≤ 2 * α * Real.log r + C) →
    ∃ᶠ r in 𝓝[>] (0 : ℝ), 4 * Real.pi * α - ε ≤ core_arithmetic_prop_lem_648 (fun t v => fderiv ℝ w t (-I * v)) β r

def IsLogNormSumExistsPred (S : Finset ℂ) (w : ℂ → ℝ) (δ : ℝ) : Prop := ContDiffOn ℝ 2 w (↑S)ᶜ ∧ (∀ t ∉ S, 0 ≤ derivDef_38 w t) ∧
  ∃ (a : ℂ → ℝ) (C : ℝ), ∀ t ∉ S, w t ≤ ∑ b ∈ S, a b * Real.log (‖t - b‖ ^ 2) + δ * Real.log (1 + ‖t‖ ^ 2) + C

def ConvexMeasureNs760 : Prop := ∀ (S : Finset ℂ) (w : ℂ → ℝ) (δ : ℝ), IsLogNormSumExistsPred S w δ →
  IntegrableOn (derivDef_38 w) (↑S)ᶜ ∧ ∫ t in (↑S)ᶜ, derivDef_38 w t ≤ 4 * Real.pi * δ

def IsContIntegrableNormFrequentlyPred : Prop := ∀ (S : Finset ℂ) (m : ℂ → ℝ) (β : Option ℂ) (ε : ℝ), ContinuousOn m (↑S)ᶜ → (∀ t ∉ S, 0 ≤ m t) →
  IntegrableOn m (↑S)ᶜ → 0 < ε → ∃ᶠ r in 𝓝[>] (0 : ℝ), core_arithmetic_prop_lem_648 (fun t v => √(m t) * ‖v‖) β r ≤ ε

def IsMvpolyPolyLogHeightNeZeroPred4 : Prop := ∀ (S : Finset ℂ) (w : ℂ → ℝ) (a : ℂ → ℂ →L[ℝ] ℝ) (m : Option ℂ → ℝ) (δ K : ℝ), IsLogNormSumExistsPred S w δ →
  ContDiffOn ℝ 1 a (↑S)ᶜ → (∀ t ∉ S, 2 * Real.pi * |derivDef_116 a t| ≤ derivDef_38 w t) → (∀ β ∈ S.insertNone, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    |core_arithmetic_prop_lem_648 (fun t => a t) β r - m β| ≤ K * core_arithmetic_prop_lem_648 (fun t v => √(derivDef_38 w t) * ‖v‖) β r) →
    |∑ β ∈ S.insertNone, m β| ≤ 2 * δ

def IsNcardAbsExistsPred30 : Prop := ∀ (Q : Polynomial ℂ) (N : ℂ → ℝ) (m k : ℕ) (C : ℝ), Q ≠ 0 → ContinuousOn N {t | Q.eval t ≠ 0} →
  (∀ t, Q.eval t ≠ 0 → ‖Q.eval t‖ ^ m * N t ^ 2 ≤ C * (1 + ‖t‖ ^ 2) ^ k ∧
    (∃ h : ℂ → ℂ, AnalyticAt ℂ h t ∧ ‖h t‖ = N t ∧ ∀ᶠ w in 𝓝 t, ‖h w‖ ≤ N w) ∧
    (N t = 0 → ∃ M, ∀ᶠ w in 𝓝 t, N w ≤ M * ‖w - t‖)) →
  (∃ t, Q.eval t ≠ 0 ∧ N t ≠ 0) → {t | Q.eval t ≠ 0 ∧ N t = 0}.Finite

def IsSumExistsPred6 : Prop := ∀ (ι : Type) (O : ι → Set ℂ), (∀ i, IsOpen (O i)) → ∃ χ : ι → ℂ → ℝ, ∀ t ∈ ⋃ i, O i,
  (∀ i, ContDiffAt ℝ 2 (χ i) t) ∧ ∃ A : Finset ι, (∀ i ∈ A, t ∈ O i) ∧
    ∀ᶠ w in 𝓝 t, ∑ i ∈ A, χ i w = 1 ∧ ∀ i ∉ A, χ i w = 0

def IsDiffOnDiffTendstoEventuallyPred2 : Prop := ∀ (n : ℕ) (O : Set (Space2 n)) (l : Filter ℕ) (f : ℕ → Space2 n → ℂ) (g : Space2 n → ℂ), l.NeBot →
  IsOpen O → (∀ j, DifferentiableOn ℂ (f j) O) → (∀ y ∈ O, ∃ s > 0, ∃ b, ∀ᶠ j in l, ∀ z ∈ ball y s, ‖f j z‖ ≤ b) →
  (∀ y ∈ O, Tendsto (fun j => f j y) l (𝓝 (g y))) → DifferentiableOn ℂ g O ∧ TendstoLocallyUniformlyOn f g l O

def FinrankMeasurableSubmoduleStruct4 : Prop := ∀ (Y : Type) [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] (A : Set Y)
  (V : Submodule ℂ (Y → ℂ)), Module.Finite ℂ V → V ≠ ⊥ → μ Aᶜ = 0 → (∀ f ∈ V, MemLp f 2 μ ∧ (f =ᵐ[μ] 0 → f = 0)) →
    ∃ f ∈ V, ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ ≤ 1 ∧ ∃ y ∈ A, (Module.finrank ℂ V : ℝ) ≤ μ.real univ * ‖f y‖ ^ 2

end Arithmetic2.MilnorWood.Order
