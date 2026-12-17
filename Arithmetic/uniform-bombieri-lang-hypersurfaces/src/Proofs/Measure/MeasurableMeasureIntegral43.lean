import Proofs.Measure.MeasureComplexEventually2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs20
open AuxNs5459 (AuxStruct22 aux_sym_1914)

def mvpolySubmoduleComplexDef : Prop := ∀ (M ι : Type) [AddCommGroup M] [Module ℂ M] [Fintype ι] (T : ι → Module.End ℂ M)
  (A : Submodule ℂ M), (∀ i j, Commute (T i) (T j)) → (∀ q, (∀ i, T i q = 0) → q = 0) → A.FG →
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, MvPolynomial.eval w P ≠ 0 →
      ∀ q ∈ A, (∑ i, w i • T i) q = 0 → q = 0

def auxDef_95 : Prop := ∀ (R ι : Type) [CommRing R] [Algebra ℂ R] [Fintype ι] (W : ι → R) (H A : Submodule ℂ R)
  (E : ℕ → Submodule ℂ R), (∀ i, ∀ g ∈ H, W i * g ∈ H) → (∀ m i, ∀ g ∈ E m, W i * g ∈ E (m + 1)) →
  (∀ m, ∀ g ∈ H, (∀ i, W i * g ∈ E (m + 1)) → g ∈ E m) → A ≤ H → A.FG →
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, MvPolynomial.eval w P ≠ 0 →
      ∀ g ∈ A, (∑ i, w i • W i) * g ∈ E 1 → g ∈ E 0

def measurableIntegralEnnrealDef : Prop := ∀ (n : ℕ) (G : AuxStruct22 (n + 1) → ℝ≥0∞), Measurable G → ∫⁻ z, G z < ⊤ → ∀ᵐ a : AuxStruct22 (n + 1),
  ∫⁻ z : AuxStruct22 n, G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) * ENNReal.ofReal (1 + aux_sym_1914 z) < ⊤

def continuousEnnrealNnrealDef : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (g : X → ℝ≥0∞), U.mvpolyEvalDef_9 →
  ContinuousOn g U.Ω → U.aux_sym_127 g < ⊤ → ∀ᵐ a : AuxStruct22 (n + 1),
    (U.slice a).aux_sym_127 (fun x => g x * ENNReal.ofReal (1 + aux_sym_1914 ((U.slice a).p x))) < ⊤

def AuxNs35 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (φ : X → ℝ), U.mvpolyEvalDef_9 →
  U.AuxNs627 φ → ∃ χ, U.AuxNs627 χ ∧ ∀ a g, U.aux_sym_8435 g → (∀ x ∉ U.Ω, g x = 0) → U.aux_sym_198 a * g ∈ U.aux_decl_76 φ → g ∈ U.aux_decl_379 χ

def auxDef_3614 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (B : X → ℝ) (m : ℕ),
  U.mvpolyEvalDef_9 → U.AuxNs670 B → 1 ≤ m → ∀ᵐ a : AuxStruct22 (n + 1), dim (U.aux_decl_76 (B + ((m + 1 : ℕ) : ℝ) • U.α)) =
    dim (U.aux_decl_76 (B + (m : ℝ) • U.α)) + dim ((U.slice a).aux_decl_76 (B + (m : ℝ) • (U.slice a).α))

def auxDef_9984 : Prop := ∀ (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X 0) (φ : X → ℝ), U.mvpolyEvalDef_9 →
  dim (U.aux_decl_76 φ) = U.aux_sym_377

def complexEventuallyNhdsDef_3 (F : ℂ → ℂ) (ν : ℤ) : Prop := ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖F s‖ ≤ c * ‖s‖ ^ ν

def complexOptionDef_12 {X ι : Type} [TopologicalSpace X] (C : aux_sym_2191 X 1) (β : ι → Option ℂ) (e : ι → ℕ) (σ : ι → ℂ → X)
    (ν : ι → ℤ) (m : ℤ) : Set (X → ℂ) :=
  {f | C.aux_sym_8435 f ∧ (∀ x ∉ C.Ω, f x = 0) ∧ ∀ i, complexEventuallyNhdsDef_3 (f ∘ σ i) (ν i - (β i).elim (m * e i) fun _ => 0)}

def complexOptionDef_10 (β : Option ℂ) (e : ℕ) : ℤ := β.elim (-(e + 1)) fun _ => e - 1

def complexContinuousExpDef : Prop := ∀ (X : Type) [TopologicalSpace X] (C : aux_sym_2191 X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (φ : X → ℝ), C.mvpolyEvalDef_9 → C.mvpolyComplexContinuousDef β e σ r → ContinuousOn φ C.Ω →
  (∀ a : Fin k → ℝ, (∀ i, complexEventuallyNhdsDef_13 (σ i) φ (a i)) →
    (C.aux_sym_127 (fun x => ENNReal.ofReal (Real.exp (φ x))) < ⊤ ↔ ∀ i, -1 < a i + complexOptionDef_10 (β i) (e i))) ∧
  ∀ (a : Fin k → ℤ) (m : ℕ), (∀ i, complexEventuallyNhdsDef_13 (σ i) φ (a i)) →
    C.aux_decl_76 (φ + (m : ℝ) • C.α) = complexOptionDef_12 C β e σ (fun i => a i - complexOptionDef_10 (β i) (e i)) m

def AuxNs1148 : Prop := ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (t : Module.End ℂ M) (F : ℤ → Submodule ℂ M)
  (ρ : ℕ), Monotone F → (∀ m f, t f ∈ F (m + 1) ↔ f ∈ F m) → (∃ m, F m = ⊥) → (∀ f, ∃ m, f ∈ F m) →
  (∀ m, (F m).FG ∧ Module.finrank ℂ (F (m + 1)) ≤ Module.finrank ℂ (F m) + ρ) →
    ∃ (k : ℕ) (b : Fin k → M) (w : Fin k → ℤ), k ≤ ρ ∧ (∀ i, b i ∈ F (w i)) ∧
      LinearIndependent ℂ (fun z : Fin k × ℕ => (t ^ z.2) (b z.1)) ∧
      ∀ m, F m = Submodule.span ℂ {f | ∃ (i : Fin k) (j : ℕ), w i + j ≤ m ∧ f = (t ^ j) (b i)}

def matrixDetComplexDef_2 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι → ℕ) (ν : ι → ℤ)
  (F : κ → ι → ℂ → ℂ), (∀ i, 0 < e i) → Fintype.card κ = ∑ i, e i →
  (∀ a i, complexEventuallyNhdsDef_3 (F a i) (ν i) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (F a i) s) →
  (∀ c : κ → ℂ, (∀ i, complexEventuallyNhdsDef_3 (∑ a, c a • F a i) (ν i + e i)) → c = 0) → ∃ c : ℂ, c ≠ 0 ∧
    Tendsto (fun u : ℂ => (Matrix.of fun a b => ∑ i, ∑ᶠ s ∈ {s : ℂ | s ^ e i = u}, F a i s * F b i s).det /
      u ^ (∑ i, (2 * ν i + e i - 1))) (𝓝[≠] 0) (𝓝 c)

def mvpolyComplexEventuallyDef_15 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : aux_sym_2191 X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (ν : Fin k → ℤ), C.mvpolyEvalDef_9 → C.mvpolyComplexContinuousDef β e σ r →
  ∃ (b : Fin C.aux_sym_377 → X → ℂ) (w : Fin C.aux_sym_377 → ℤ), (∀ a, b a ∈ complexOptionDef_12 C β e σ ν (w a)) ∧
    (∀ᶠ m : ℕ in atTop, (dim (complexOptionDef_12 C β e σ ν m) : ℤ) = ∑ a, (m - w a + 1)) ∧ ∀ c : Fin C.aux_sym_377 → ℂ,
      (∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → (∀ x ∈ C.aux_sym_124 ξ, ∑ a, c a * b a x = 0) → c = 0) ∧
      (∀ z : ℂ, MvPolynomial.eval (fun _ => z) C.Δ = 0 →
        (∀ i, β i = some z → complexEventuallyNhdsDef_3 (∑ a, c a • (b a ∘ σ i)) (ν i + e i)) → c = 0) ∧
      ((∀ i, β i = none → complexEventuallyNhdsDef_3 (∑ a, c a • fun s => s ^ (w a * e i) * b a (σ i s)) (ν i + e i)) → c = 0)

def complexEventuallyFilterDef : Prop := ∀ (X : Type) [TopologicalSpace X] (C : aux_sym_2191 X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (ν : Fin k → ℤ), C.mvpolyEvalDef_9 → C.mvpolyComplexContinuousDef β e σ r → ∀ᶠ m : ℕ in atTop,
    2 * (dim (complexOptionDef_12 C β e σ ν m) : ℤ) = 2 * (m + 1) * C.aux_sym_377 - ∑ i, (2 * ν i + e i - 1)

def complexOptionSumDef_7 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : aux_sym_2191 X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (B : X → ℝ) (m : ℕ), C.mvpolyEvalDef_9 → C.mvpolyComplexContinuousDef β e σ r → C.AuxNs670 B → 1 ≤ m →
    2 * (dim (C.aux_decl_76 (B + (m : ℝ) • C.α)) : ℝ) = 2 * m * C.aux_sym_377 + 2 * C.aux_sym_327 B + ∑ i, (complexOptionDef_10 (β i) (e i) : ℝ)

def AuxNs3488 : Prop := mvpolySubmoduleComplexDef → auxDef_95

def auxDef_968 : Prop := AuxNs263 → auxDef_95 → auxDef_60

def auxDef_3770 : Prop := AuxNs263 → complexDef_10

def auxDef_7461 : Prop := AuxNs263 → measurableIntegralEnnrealDef → continuousEnnrealNnrealDef

def auxDef_2367 : Prop := AuxNs263 → AuxNs35

def auxDef_7261 : Prop := AuxNs263 → AuxNs447 → auxDef_95 → complexDef_10 → continuousEnnrealNnrealDef → AuxNs35 → auxDef_3614

def AuxNs2620 : Prop := AuxNs263 → auxDef_9984

def auxDef_7802 : Prop := AuxNs263 → auxDef_3614 → auxDef_9934

def auxDef_13478 : Prop := AuxNs263 → continuousEnnrealNnrealDef → eventuallyContinuousExpDef

def auxDef_5902 : Prop := AuxNs263 → auxDef_8153 → AuxNs308

def auxDef_5130 : Prop := AuxNs263 → complexContinuousExpDef

def auxDef_5395 : Prop := AuxNs263 → AuxNs308 → AuxNs1148 → mvpolyComplexEventuallyDef_15

def auxDef_8259 : Prop := AuxNs263 → matrixDetComplexDef_2 → mvpolyComplexEventuallyDef_15 → complexEventuallyFilterDef

def auxDef_13005 : Prop := AuxNs263 → auxDef_3614 → auxDef_9984 → complexContinuousExpDef → complexEventuallyFilterDef → complexOptionSumDef_7

def auxDef_5245 : Prop := AuxNs263 → complexOptionSumDef_7 → auxDef_12509

def auxDef_11794 : Prop := AuxNs263 → complexContinuousExpDef → complexOptionSumDef_7 → AuxNs47

structure AuxNs5867 : Prop where
  fld_1144 : mvpolySubmoduleComplexDef
  fld_1280 : measurableIntegralEnnrealDef
  aux_sym_1906 : AuxNs1148
  fld_343 : matrixDetComplexDef_2
  saturation : AuxNs3488
  aux_sym_4842 : auxDef_968
  aux_sym_1557 : auxDef_3770
  aux_sym_7183 : auxDef_7461
  aux_sym_394 : auxDef_2367
  aux_sym_5712 : auxDef_7261
  pointCount : AuxNs2620
  aux_sym_5551 : auxDef_7802
  aux_sym_5147 : auxDef_13478
  separation : auxDef_5902
  aux_sym_1299 : auxDef_5130
  aux_sym_614 : auxDef_5395
  aux_sym_7500 : auxDef_8259
  aux_sym_1828 : auxDef_13005
  aux_sym_3234 : auxDef_5245
  adjunction : auxDef_11794

theorem AuxNs5867.top (s : AuxNs5867) (l : AuxNs263) (x : AuxNs447) (p : auxDef_8153) :
    AuxNs4497 := by
  have saturation := s.saturation s.fld_1144
  have aux_sym_4842 := s.aux_sym_4842 l saturation
  have aux_sym_1557 := s.aux_sym_1557 l
  have aux_sym_7183 := s.aux_sym_7183 l s.fld_1280
  have aux_sym_394 := s.aux_sym_394 l
  have aux_sym_5712 := s.aux_sym_5712 l x saturation aux_sym_1557 aux_sym_7183 aux_sym_394
  have pointCount := s.pointCount l
  have aux_sym_5551 := s.aux_sym_5551 l aux_sym_5712
  have aux_sym_5147 := s.aux_sym_5147 l aux_sym_7183
  have separation := s.separation l p
  have aux_sym_1299 := s.aux_sym_1299 l
  have aux_sym_614 := s.aux_sym_614 l separation s.aux_sym_1906
  have aux_sym_7500 := s.aux_sym_7500 l s.fld_343 aux_sym_614
  have aux_sym_1828 := s.aux_sym_1828 l aux_sym_5712 pointCount aux_sym_1299 aux_sym_7500
  have aux_sym_3234 := s.aux_sym_3234 l aux_sym_1828
  have adjunction := s.adjunction l aux_sym_1299 aux_sym_1828
  exact ⟨aux_sym_4842, aux_sym_1557, aux_sym_5551, aux_sym_5147, aux_sym_3234, adjunction, separation⟩

end aux_sym_5167.aux_sym_7962.AuxNs20
