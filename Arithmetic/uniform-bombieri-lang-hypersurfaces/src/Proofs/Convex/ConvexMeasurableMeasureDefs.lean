import Proofs.Convex.ConvexMeasurableMeasure2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace aux_sym_5167.aux_sym_7962.AuxNs289
open AuxNs5459 (AuxStruct22 aux_sym_1914 aux_sym_3547 aux_sym_310 aux_sym_1609 aux_decl_1015 auxDef_8083 compactDef_5)

structure AuxNs2555 (Y : Type) [MeasurableSpace Y] (n : ℕ) where
  p : Y → AuxStruct22 n
  sec : Y → AuxStruct22 n → Y
  base : Set (AuxStruct22 n)
  μ : Measure Y

def wt {Y : Type} (f : Y → ℂ) (φ : Y → ℝ) (x : Y) : ℝ≥0∞ := ENNReal.ofReal (‖f x‖ ^ 2 * Real.exp (-φ x))

namespace AuxNs2555
variable {Y : Type} [MeasurableSpace Y] {n : ℕ} (C : AuxNs2555 Y n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def aux_sym_94 : Set Y := C.p ⁻¹' C.base

def aux_decl_105 (B : Set (AuxStruct22 n)) : AuxNs2555 Y n := ⟨C.p, C.sec, B, C.μ.restrict (C.p ⁻¹' B)⟩

def auxDef_101 (f : Y → E) : Prop := ∀ x ∈ C.aux_sym_94, ContDiffAt ℝ ∞ (f ∘ C.sec x) (C.p x)

def aux_sym_8435 (f : Y → ℂ) : Prop := ∀ x ∈ C.aux_sym_94, DifferentiableAt ℂ (f ∘ C.sec x) (C.p x)

def aux_sym_5807 (φ : Y → ℝ) (x : Y) (v : AuxStruct22 n) : ℝ := aux_sym_3547 (φ ∘ C.sec x) (C.p x) v

def aux_sym_5325 (u : Y → ℂ) (x : Y) : AuxStruct22 n := aux_sym_5438 (u ∘ C.sec x) (C.p x)

def aux_sym_3308 (a : Y → AuxStruct22 n) (x : Y) : ℂ := complexSumDef_55 (a ∘ C.sec x) (C.p x)

def aux_decl_1008 (φ : Y → ℝ) : Prop := C.auxDef_101 φ ∧ ∀ x ∈ C.aux_sym_94, ∀ v, 0 ≤ C.aux_sym_5807 φ x v

def AuxNs124 (v : Y → AuxStruct22 n) : Prop := ∀ x ∈ C.aux_sym_94, ∃ g : AuxStruct22 n → ℂ,
  ∀ᶠ ξ in 𝓝 (C.p x), ContDiffAt ℝ ∞ g ξ ∧ aux_sym_5438 g ξ = v (C.sec x ξ)

def AuxNs6072 (u : Y → ℂ) (v : Y → AuxStruct22 n) : Prop := C.auxDef_101 u ∧ ∀ x ∈ C.aux_sym_94, C.aux_sym_5325 u x = v x

def compactDef (K : Set (AuxStruct22 n)) (f : Y → E) : Prop := IsCompact K ∧ K ⊆ C.base ∧ ∀ x ∈ C.aux_sym_94, C.p x ∉ K → f x = 0

def lift (O : Set (AuxStruct22 n)) (σ : AuxStruct22 n → Y) (θ : AuxStruct22 n → E) : Y → E := (σ '' O).indicator (θ ∘ C.p)

def α (x : Y) : ℝ := Real.log (1 + aux_sym_1914 (C.p x))

def aux_sym_7183 (C : AuxNs2555 Y (n + 1)) (a : AuxStruct22 (n + 1)) (g : Y → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ η, ∑' x : C.p ⁻¹' {aux_sym_240 a η}, g x

variable [TopologicalSpace Y]

def auxDef_2664 (O : Set (AuxStruct22 n)) (σ : AuxStruct22 n → Y) : Prop :=
  IsOpen O ∧ O ⊆ C.base ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, C.p (σ ξ) = ξ

def AuxNs55 (O : Set (AuxStruct22 n)) {d : ℕ} (σ : Fin d → AuxStruct22 n → Y) : Prop :=
  (∀ i, C.auxDef_2664 O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (C.p ⁻¹' {ξ})

structure aux_sym_8606 : Prop where
  t2 : T2Space Y
  second : SecondCountableTopology Y
  borel : BorelSpace Y
  isOpen : IsOpen C.base
  cont : Continuous C.p
  sec : ∀ x ∈ C.aux_sym_94, (∃ O, C.auxDef_2664 O (C.sec x) ∧ C.p x ∈ O) ∧ ∀ᶠ y in 𝓝 x, C.sec x (C.p y) = y
  split : ∀ O, IsOpen O → Convex ℝ O → O ⊆ C.base → ∃ (d : ℕ) (σ : Fin d → AuxStruct22 n → Y), C.AuxNs55 O σ
  mass : ∀ g : Y → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x

def aux_sym_223 (v : Y → AuxStruct22 n) : Prop := ∀ O σ, C.auxDef_2664 O σ → integralComplexDef_12 O (v ∘ σ) 0

def complexDef_408 (a : Y → AuxStruct22 n) (b : Y → ℂ) : Prop := ∀ O σ, C.auxDef_2664 O σ → integralComplexSumDef O (a ∘ σ) (b ∘ σ)

def complexDerivDef_27 (C : AuxNs2555 Y (n + 1)) (a : AuxStruct22 (n + 1)) (f : Y → ℂ) : Prop :=
  ∀ O σ, C.auxDef_2664 O σ → DifferentiableOn ℂ (fun η => f (σ (aux_sym_240 a η))) (aux_sym_240 a ⁻¹' O)

structure aux_decl_610 : Prop where
  restrict : ∀ B, IsOpen B → B ⊆ C.base → (C.aux_decl_105 B).aux_sym_8606
  fld_2276 : ∀ x ∈ C.aux_sym_94, C.sec x (C.p x) = x
  eventually_nhds_fld : ∀ x ∈ C.aux_sym_94, ∀ᶠ ξ in 𝓝 (C.p x), C.sec x ξ ∈ C.aux_sym_94 ∧ C.p (C.sec x ξ) = ξ ∧ C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] C.sec x
  aux_sym_8886 : ∀ O σ, C.auxDef_2664 O σ → IsOpen (σ '' O) ∧ ∀ ξ ∈ O, C.sec (σ ξ) =ᶠ[𝓝 ξ] σ
  unique : ∀ O σ σ', C.auxDef_2664 O σ → C.auxDef_2664 O σ' → IsPreconnected O → (∃ ξ ∈ O, σ ξ = σ' ξ) → EqOn σ σ' O
  proper : ∀ K, IsCompact K → K ⊆ C.base → IsCompact (C.p ⁻¹' K)
  smooth : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Y → E), C.auxDef_101 f →
    ContinuousOn f C.aux_sym_94 ∧ ∀ O σ, C.auxDef_2664 O σ → ContDiffOn ℝ ∞ (f ∘ σ) O
  pull : ∀ (E : Type) (f : AuxStruct22 n → E), ∀ x ∈ C.aux_sym_94, (fun y => f (C.p y)) ∘ C.sec x =ᶠ[𝓝 (C.p x)] f
  aux_sym_5811 : ∀ f, C.aux_sym_8435 f → C.auxDef_101 f ∧ (∀ x ∈ C.aux_sym_94, AnalyticAt ℂ (f ∘ C.sec x) (C.p x)) ∧
    ∀ O σ, C.auxDef_2664 O σ → DifferentiableOn ℂ (f ∘ σ) O
  lift : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (O : Set (AuxStruct22 n)) (σ : AuxStruct22 n → Y) (θ : AuxStruct22 n → E),
    C.auxDef_2664 O σ → ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ O →
      C.auxDef_101 (C.lift O σ θ) ∧ C.compactDef (tsupport θ) (C.lift O σ θ) ∧ ∀ x ∈ C.aux_sym_94,
        (x ∈ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] θ) ∧ (x ∉ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] 0)

structure MeasurableMeasureIntegralStruct : Prop where
  fld_2129 : ∀ᵐ x ∂C.μ, x ∈ C.aux_sym_94
  finite : ∀ K, IsCompact K → K ⊆ C.base → C.μ (C.p ⁻¹' K) < ⊤
  fibre : ∀ g : Y → ℝ≥0∞, ContinuousOn g C.aux_sym_94 → ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x
  split : ∀ O d (σ : Fin d → AuxStruct22 n → Y), IsOpen O → C.AuxNs55 O σ →
    C.μ.restrict (C.p ⁻¹' O) = ∑ i, C.μ.restrict (σ i '' O)
  aux_sym_6908 : ∀ O σ, C.auxDef_2664 O σ → (∀ P : Y → Prop, (∀ᵐ x ∂C.μ.restrict (σ '' O), P x) ↔
    ∀ᵐ ξ ∂volume.restrict O, P (σ ξ)) ∧ ∀ g : Y → ℝ≥0∞, ∫⁻ x in σ '' O, g x ∂C.μ = ∫⁻ ξ in O, g (σ ξ)
  aux_sym_8886 : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (O : Set (AuxStruct22 n)) (σ : AuxStruct22 n → Y) (g : Y → E),
    C.auxDef_2664 O σ → ∫ x in σ '' O, g x ∂C.μ = ∫ ξ in O, g (σ ξ) ∧
      ∀ q, MemLp g q (C.μ.restrict (σ '' O)) ↔ MemLp (g ∘ σ) q (volume.restrict O)
  cont : ∀ (E : Type) [NormedAddCommGroup E] (g : Y → E), ContinuousOn g C.aux_sym_94 → AEStronglyMeasurable g C.μ ∧
    (∀ K q, C.compactDef K g → MemLp g q C.μ) ∧ ∀ W, IsOpen W → IsCompact (closure W) → closure W ⊆ C.base →
      (∃ b, ∀ x ∈ C.p ⁻¹' W, ‖g x‖ ≤ b) ∧ ∀ q, MemLp g q (C.aux_decl_105 W).μ

structure AuxNs5246 : Prop where
  exact : ∀ v, C.AuxNs124 v → C.auxDef_101 v ∧ C.aux_sym_223 v
  aux_sym_5325 : ∀ u, C.auxDef_101 u → C.AuxNs124 (C.aux_sym_5325 u) ∧ ∀ K, C.compactDef K u → C.compactDef K (C.aux_sym_5325 u)
  aux_sym_3308 : ∀ a, C.auxDef_101 a → C.auxDef_101 (C.aux_sym_3308 a) ∧ C.complexDef_408 a (C.aux_sym_3308 a) ∧ ∀ K, C.compactDef K a → C.compactDef K (C.aux_sym_3308 a)
  linear : ∀ (a a' : Y → AuxStruct22 n) (c : ℂ), C.auxDef_101 a → C.auxDef_101 a' → C.auxDef_101 (a + a') ∧ C.auxDef_101 (c • a) ∧
    ∀ x ∈ C.aux_sym_94, C.aux_sym_3308 (a + a') x = C.aux_sym_3308 a x + C.aux_sym_3308 a' x ∧ C.aux_sym_3308 (c • a) x = c * C.aux_sym_3308 a x
  aux_sym_5807 : ∀ (φ : Y → ℝ) (κ : AuxStruct22 n → ℝ), C.auxDef_101 φ → ContDiffOn ℝ ∞ κ C.base → C.auxDef_101 (fun x => φ x + κ (C.p x)) ∧
    ∀ x ∈ C.aux_sym_94, ∀ v, C.aux_sym_5807 (fun x => φ x + κ (C.p x)) x v = C.aux_sym_5807 φ x v + aux_sym_3547 κ (C.p x) v

end AuxNs2555

def AuxNs366 (P : ∀ {Y : Type} [MeasurableSpace Y] {n : ℕ}, AuxNs2555 Y n → [TopologicalSpace Y] → Prop) : Prop :=
  ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : AuxNs2555 Y n), C.aux_sym_8606 → P C

def auxDef_13218 : Prop := AuxNs366 AuxNs2555.aux_decl_610

def auxDef_4971 : Prop := AuxNs366 AuxNs2555.MeasurableMeasureIntegralStruct

def aux_decl_748 : Prop := AuxNs366 AuxNs2555.AuxNs5246

end aux_sym_5167.aux_sym_7962.AuxNs289
