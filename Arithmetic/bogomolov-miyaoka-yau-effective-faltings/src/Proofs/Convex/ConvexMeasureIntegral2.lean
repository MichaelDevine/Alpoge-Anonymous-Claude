import Proofs.Measure.MeasureComplexFrequently

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
open AuxNs5459 (AuxStruct22 aux_sym_1914 AuxNs2591)

variable {X : Type} {n d : ℕ}

def aux_decl_80 (h_step_10285 : AuxStruct22 n) (ρ : Fin n → ℝ) : Set (AuxStruct22 n) := {ζ | ∀ i, ‖ζ i - h_step_10285 i‖ < ρ i}

def AuxNs225 {R : Type} [CommMonoid R] (a : Fin n → ℕ) (z : Fin n → R) : R := ∏ i with 0 < a i, z i

def aux_sym_10411 {R : Type} [CommRing R] (y : Fin d → R) : R := ∏ i, ∏ j ∈ Finset.univ.erase i, (y i - y j)

structure AuxNs444 (X : Type) (n : ℕ) where
  V : aux_sym_2191 X n
  J : X → ℂ
  c : AuxStruct22 n
  r : ℝ
  ι : AuxStruct22 n → X

namespace AuxNs444
variable (T : AuxNs444 X n)

def aux_sym_94 : Set (AuxStruct22 n) := {ζ ∈ ball T.c (2 * T.r) | MvPolynomial.eval ζ T.V.Δ ≠ 0}

def AuxNs202 (φ : X → ℝ) (l : AuxStruct22 n → ℂ) : Prop :=
  ∃ C, ∀ ζ ∈ T.aux_sym_94, l ζ ≠ 0 ∧ |φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)| ≤ C

def aux_sym_72 (φ : X → ℝ) : Prop := ∃ l, DifferentiableOn ℂ l T.aux_sym_94 ∧ T.AuxNs202 φ l

def AuxNs5304 (y : X → AuxStruct22 d) (a : Fin n → ℕ) : Prop := ∃ (l : Fin d) (Y : AuxStruct22 n → AuxStruct22 d) (C : ℝ),
  ContinuousOn Y (ball T.c (2 * T.r)) ∧ (∀ ζ ∈ T.aux_sym_94, y (T.ι ζ) = y (T.ι ζ) l • Y ζ) ∧ ∀ ζ ∈ ball T.c (2 * T.r),
    ‖Y ζ‖ ≤ C ∧ ‖∏ i, ζ i ^ a i‖ ≤ C * ‖aux_sym_10411 (Y ζ)‖ ∧ ‖aux_sym_10411 (Y ζ)‖ ≤ C * ‖∏ i, ζ i ^ a i‖

def AuxNs6217 [TopologicalSpace X] (U : aux_sym_2191 X n) : Prop := U.auxDef_8378 T.V T.J ∧ 0 < T.r ∧ T.V.auxDef_2664 T.aux_sym_94 T.ι

end AuxNs444

variable [TopologicalSpace X]

def AuxNs295 {N : ℕ} (U : aux_sym_2191 X n) (T : Fin N → AuxNs444 X n) : Prop := (∀ γ, (T γ).AuxNs6217 U) ∧
  ∀ x ∈ U.Ω, (∀ γ, x ∈ (T γ).V.Ω) → ∃ γ, (T γ).V.p x ∈ ball (T γ).c (T γ).r ∧ (T γ).ι ((T γ).V.p x) = x

structure aux_decl_856 {N : ℕ} (U : aux_sym_2191 X n) (y : X → AuxStruct22 d) (κ : X → ℝ) (T : Fin N → AuxNs444 X n) (σ : Fin N → X → ℂ)
    (a : Fin N → Fin n → ℕ) (c : ℕ) : Prop where
  covers : AuxNs295 U T
  free : U.AuxNs670 (κ + (c : ℝ) • U.α)
  aux_sym_5811 : ∀ γ, U.aux_sym_8435 (σ γ)
  aux_sym_4197 : ∀ γ, (T γ).AuxNs202 U.α (σ γ ∘ (T γ).ι)
  monomial : ∀ γ, (T γ).AuxNs5304 y (a γ)
  canonical : ∀ γ, (T γ).AuxNs202 κ fun ζ => (T γ).J ((T γ).ι ζ) / AuxNs225 (a γ) ζ
  aux_sym_889 : ∀ γ, ∃ C, ∀ x ∈ (T γ).V.Ω, ‖σ γ x‖ ^ (2 * c) * (1 + aux_sym_1914 ((T γ).V.p x)) ≤ C * Real.exp (c * U.α x)
  jacobian : ∀ γ γ', ∃ C, ∀ ζ ∈ (T γ').aux_sym_94, ∀ x ∈ (T γ).V.Ω, x = (T γ').ι ζ →
    ‖σ γ x‖ ^ (2 * c) * ‖(T γ').J x‖ ^ 2 ≤ C * Real.exp (c * U.α x) * ‖(T γ).J x‖ ^ 2

def convexMeasureMvpolyDef : Prop := ∀ (n : ℕ) (O : Set (AuxStruct22 n)) (Δ : MvPolynomial (Fin n) ℂ), IsOpen O → Δ ≠ 0 →
  O ⊆ closure {ζ ∈ O | MvPolynomial.eval ζ Δ ≠ 0} ∧ volume {ζ : AuxStruct22 n | MvPolynomial.eval ζ Δ = 0} = 0 ∧
    (Convex ℝ O → IsPreconnected {ζ ∈ O | MvPolynomial.eval ζ Δ ≠ 0})

def integralMvpolyComplexDef_3 : Prop := ∀ (n : ℕ) (h_step_10285 : AuxStruct22 n) (ρ : Fin n → ℝ) (Δ : MvPolynomial (Fin n) ℂ) (F : AuxStruct22 n → ℂ),
  (∀ i, 0 < ρ i) → MvPolynomial.eval h_step_10285 Δ ≠ 0 → DifferentiableOn ℂ F {ζ ∈ aux_decl_80 h_step_10285 ρ | MvPolynomial.eval ζ Δ ≠ 0} →
    ENNReal.ofReal (‖F h_step_10285‖ ^ 2 * ∏ i, ρ i ^ 2) ≤ ∫⁻ ζ in {ζ ∈ aux_decl_80 h_step_10285 ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2

def measureComplexNhdsDef : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (V : Fin N → aux_sym_2191 X n)
  (J : Fin N → X → ℂ), U.auxDef_10289 → (∀ γ, U.auxDef_8378 (V γ) (J γ)) →
  volume (U.p '' {x ∈ U.Ω | ∃ γ, x ∉ (V γ).Ω}) = 0 ∧ (∀ γ, ∀ x ∈ (V γ).Ω, (V γ).Ω ∈ 𝓝[U.Ω] x) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.AuxNs151 π e →
      π ⁻¹' U.Ω ⊆ closure (π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (V γ).Ω})

def convexMvpolyContinuousDef : Prop := ∀ (n d e : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (V : aux_sym_2191 X n)
  (y : X → AuxStruct22 d) (π : X' → X) (O : Set (AuxStruct22 n)) (ι : AuxStruct22 n → X) (Y : AuxStruct22 n → AuxStruct22 d) (h_step_10285 : AuxStruct22 n) (z₀ : X'),
  V.AuxNs151 π e → continuousDef_19 y π → IsOpen O → Convex ℝ O → V.auxDef_2664 {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0} ι →
  ContinuousOn Y O → (∀ ζ ∈ O, Function.Injective (Y ζ) ∧ (MvPolynomial.eval ζ V.Δ ≠ 0 → Y ζ = y (ι ζ))) →
  h_step_10285 ∈ O → MvPolynomial.eval h_step_10285 V.Δ ≠ 0 → π z₀ = ι h_step_10285 →
    ∃ τ, (V.pull π).auxDef_2664 {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0} τ ∧ τ h_step_10285 = z₀ ∧
      ∀ ζ ∈ O, MvPolynomial.eval ζ V.Δ ≠ 0 → π (τ ζ) = ι ζ

def complexContinuousDistDef_4 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (T : AuxNs444 X n) (φ : X → ℝ),
  U.auxDef_10289 → T.AuxNs6217 U → ContinuousOn φ U.Ω → T.aux_sym_72 φ → ∃ C ≥ (0 : ℝ), ∀ (X' : Type) [TopologicalSpace X']
    (π : X' → X) (e : ℕ) (f : X' → ℂ) (M : ℝ≥0) (h_step_10285 : AuxStruct22 n) (ρ : Fin n → ℝ) (τ : AuxStruct22 n → X'), U.AuxNs151 π e →
    (U.pull π).aux_sym_8435 f → (U.pull π).aux_sym_127 (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ (π z)))) ≤ M →
    (∀ i, 0 < ρ i) → h_step_10285 ∈ T.aux_sym_94 → aux_decl_80 h_step_10285 ρ ⊆ ball T.c (2 * T.r) → (T.V.pull π).auxDef_2664 (aux_decl_80 h_step_10285 ρ ∩ T.aux_sym_94) τ →
    (∀ ζ ∈ aux_decl_80 h_step_10285 ρ ∩ T.aux_sym_94, π (τ ζ) = T.ι ζ) →
      ‖f (τ h_step_10285)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι h_step_10285)) * ‖T.J (T.ι h_step_10285)‖ ^ 2

def complexDef_54 (P : ∀ {n d N : ℕ} {X : Type} [TopologicalSpace X], aux_sym_2191 X n → (X → AuxStruct22 (d + 2)) → (X → ℝ) →
    (Fin N → AuxNs444 X n) → ℕ → Prop) : Prop :=
  ∀ (n d N c : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (y : X → AuxStruct22 (d + 2)) (κ : X → ℝ)
    (T : Fin N → AuxNs444 X n) (σ : Fin N → X → ℂ) (a : Fin N → Fin n → ℕ), U.auxDef_10289 → U.continuousDef_25 y →
      aux_decl_856 U y κ T σ a c → P U y κ T c

def continuousDef_15 : Prop := complexDef_54 fun U y κ T _ => ∀ v,
  U.AuxNs627 (U.aux_sym_113 y κ v) ∧ ContinuousOn (U.aux_sym_113 y κ v) U.Ω ∧ ∀ γ, (T γ).aux_sym_72 (U.aux_sym_113 y κ v)

def integralContinuousNormDef : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (T : Fin N → AuxNs444 X n) (G : X → ℝ),
  U.auxDef_10289 → AuxNs295 U T → ContinuousOn G U.Ω →
  (∀ γ, ∫⁻ ζ in (T γ).aux_sym_94, ENNReal.ofReal (G ((T γ).ι ζ) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2) < ⊤) →
    U.aux_sym_127 (fun x => ENNReal.ofReal (G x)) < ⊤

def integralDistNormDef : Prop := ∀ (n : ℕ) (a : Fin n → ℕ) (c : AuxStruct22 n) (R : ℝ), ∀ ε > (0 : ℝ),
  ∫⁻ ζ in ball c R, ENNReal.ofReal ((‖∏ i, ζ i ^ a i‖ ^ 2) ^ ε / ‖AuxNs225 a ζ‖ ^ 2) < ⊤

def AuxNs6670 : Prop := complexDef_54 fun U y κ _ _ =>
  ∀ ε > (0 : ℝ), U.aux_sym_127 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * aux_sym_153 y x))) < ⊤

def auxDef_10442 : Prop := complexDef_54 fun {_ _ _ X} _ U y κ _ _ => ∀ (v : ℤ × ℤ × ℤ) (X' : Type) [TopologicalSpace X']
  (π : X' → X) (e : ℕ), U.AuxNs151 π e → continuousDef_19 y π →
    (U.pull π).aux_decl_76 (U.aux_sym_113 y κ v ∘ π) ⊆ (U.pull π).aux_decl_379 ((κ + U.aux_sym_113 y κ v) ∘ π)

def complexNormExpDef_19 : Prop := complexDef_54 fun {n _ _ X} _ U y κ T c => ∀ (v : ℤ × ℤ × ℤ) (k r : ℕ) (s : Fin r → X → ℂ), 0 < k →
  (∀ i, s i ∈ U.aux_decl_379 ((k : ℝ) • U.aux_sym_113 y κ v)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω, (∀ γ, x₀ ∈ (T γ).V.Ω) → ∃ f, U.aux_sym_8435 f ∧
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (U.aux_sym_113 y κ v x + (c * (n + 2) : ℕ) * U.α x)) ∧
      aux_sym_273 s x₀ ^ (k : ℝ)⁻¹ * Real.exp ((c * (n + 2) : ℕ) * U.α x₀) ≤ ‖f x₀‖ ^ 2

def continuousNormExpDef : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (φ G : X → ℝ) (A : Set X) (C : ℝ),
  U.mvpolyEvalDef_9 → U.AuxNs627 φ → ContinuousOn G U.Ω → A ⊆ U.Ω →
  (∀ x₀ ∈ A, ∃ f, U.aux_sym_8435 f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) ∧ G x₀ ≤ ‖f x₀‖ ^ 2) →
    ∀ x₀ ∈ U.Ω ∩ closure A, ∃ f, U.aux_sym_8435 f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) ∧ G x₀ ≤ ‖f x₀‖ ^ 2

def AuxNs98 : Prop := complexDef_54 fun U y κ _ _ => U.AuxNs3658 y κ

def auxDef_9643 : Prop := AuxNs2591 → integralComplexDerivDef_13 → convexMeasureMvpolyDef → integralMvpolyComplexDef_3
def auxDef_13692 : Prop := AuxNs263 → measureComplexNhdsDef
def auxDef_534 : Prop := convexMeasureMvpolyDef → convexMvpolyContinuousDef
def auxDef_11342 : Prop := AuxNs263 → integralMvpolyComplexDef_3 → complexContinuousDistDef_4
def auxDef_7183 : Prop := AuxNs263 → continuousDef_15
def auxDef_3708 : Prop := AuxNs263 → measureComplexNhdsDef → integralContinuousNormDef
def auxDef_1516 : Prop := AuxNs263 → continuousDef_15 → integralContinuousNormDef → integralDistNormDef → AuxNs6670
def auxDef_12877 : Prop := AuxNs263 → measureComplexNhdsDef → convexMvpolyContinuousDef → complexContinuousDistDef_4 → continuousDef_15 → auxDef_10442
def auxDef_13406 : Prop := AuxNs263 → auxDef_8153 → measureComplexNhdsDef → complexContinuousDistDef_4 → continuousDef_15 → complexNormExpDef_19
def auxDef_667 : Prop := AuxNs263 → continuousNormExpDef
def auxDef_5094 : Prop := AuxNs263 → measureComplexNhdsDef → continuousDef_15 → AuxNs6670 → auxDef_10442 → complexNormExpDef_19 → continuousNormExpDef → AuxNs98

theorem aux_lem_7047 (aux_sym_5811 : AuxNs2591) (connected : convexMeasureMvpolyDef) (mean : auxDef_9643) (common : auxDef_13692)
    (lift : auxDef_534) (bound : auxDef_11342) (comb : auxDef_7183) (cover : auxDef_3708)
    (integral : integralDistNormDef) (finite : auxDef_1516) (aux_sym_889 : auxDef_12877) (h_step_52121 : auxDef_13406) (limit : auxDef_667)
    (canonical : auxDef_5094) (aux_sym_8186 : AuxNs263) (point : auxDef_8153) : AuxNs98 :=
  have hc := common aux_sym_8186
  have hb := bound aux_sym_8186 (mean aux_sym_5811 aux_sym_8186.aux_sym_4003 connected)
  canonical aux_sym_8186 hc (comb aux_sym_8186) (finite aux_sym_8186 (comb aux_sym_8186) (cover aux_sym_8186 hc) integral)
    (aux_sym_889 aux_sym_8186 hc (lift connected) hb (comb aux_sym_8186)) (h_step_52121 aux_sym_8186 point hc hb (comb aux_sym_8186)) (limit aux_sym_8186)

end aux_sym_5167.aux_sym_7962.aux_sym_279
