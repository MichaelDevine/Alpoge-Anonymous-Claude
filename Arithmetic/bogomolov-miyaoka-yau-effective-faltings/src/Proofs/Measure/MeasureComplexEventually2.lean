import Proofs.Measure.MeasureComplexFrequently

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962
open AuxNs5459 (AuxStruct22 aux_sym_1914)

def auxDef_60 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (φ B : X → ℝ), U.auxDef_10289 →
  U.AuxNs627 φ → U.AuxNs670 B → 2 * dim (U.aux_decl_76 φ) ≤ dim (U.aux_decl_76 (φ + B)) + dim (U.aux_decl_76 (φ - B))

def aux_sym_2191.aux_sym_198 {X : Type} {n : ℕ} (U : aux_sym_2191 X (n + 1)) (a : AuxStruct22 (n + 1)) (x : X) : ℂ :=
  U.p x 0 - (a 0 + ∑ i : Fin n, a i.succ * U.p x i.succ)

def complexDef_10 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (a : AuxStruct22 (n + 1))
  (f : X → ℂ), U.mvpolyEvalDef_9 → U.aux_sym_8435 f → ((∀ x ∈ U.Ω, U.aux_sym_198 a x * f x = 0) → ∀ x ∈ U.Ω, f x = 0) ∧
  ((∀ x ∈ (U.slice a).Ω, f x = 0) → ∃ g, U.aux_sym_8435 g ∧ ∀ x ∈ U.Ω, f x = U.aux_sym_198 a x * g x) ∧
  ((U.slice a).Δ ≠ 0 → (∀ u : ℕ, ∃ g, U.aux_sym_8435 g ∧ ∀ x ∈ U.Ω, f x = U.aux_sym_198 a x ^ u * g x) → ∀ x ∈ U.Ω, f x = 0)

def auxDef_9934 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (B : X → ℝ), U.mvpolyEvalDef_9 →
  U.AuxNs670 B → ∀ᶠ L in aux_sym_51 n, ∀ m : ℕ, 1 ≤ m →
    (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.aux_decl_76 (B + (k : ℝ) • U.α)) : ℤ)) m =
      dim ((U.aux_sym_215 L).aux_decl_76 (B + (m : ℝ) • (U.aux_sym_215 L).α))

def eventuallyContinuousExpDef : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (φ : X → ℝ), U.mvpolyEvalDef_9 →
  ContinuousOn φ U.Ω → U.aux_sym_127 (fun x => ENNReal.ofReal (Real.exp (φ x))) < ⊤ → ∀ᶠ L in aux_sym_51 n,
    (U.aux_sym_215 L).aux_sym_127 (fun x => ENNReal.ofReal (Real.exp (φ x + n * (U.aux_sym_215 L).α x))) < ⊤

def auxDef_12509 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : aux_sym_2191 X 1) (B : X → ℝ) (m : ℕ), C.mvpolyEvalDef_9 →
  C.AuxNs670 B → 1 ≤ m → (dim (C.aux_decl_76 (B + (m : ℝ) • C.α)) : ℝ) = m * C.aux_sym_377 + C.aux_sym_327 B + C.aux_sym_2928

def AuxNs47 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : aux_sym_2191 X 1) (κ θ : X → ℝ) (ε : ℝ), C.mvpolyEvalDef_9 →
  C.AuxNs179 κ → C.AuxNs179 θ → C.Le 0 θ → 0 ≤ ε →
  C.aux_sym_127 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤ → C.aux_sym_327 κ - (1 + ε) * C.aux_sym_327 θ ≤ 2 * C.aux_sym_2928

def AuxNs308 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n), U.mvpolyEvalDef_9 → ∃ c : ℕ,
  ∀ x₀ ∈ U.Ω, ∃ f ∈ U.aux_decl_379 ((c : ℝ) • U.α), f x₀ = 1 ∧ ∀ x ∈ U.aux_sym_124 (U.p x₀), x ≠ x₀ → f x = 0

structure AuxNs4497 : Prop where
  aux_sym_4842 : auxDef_60
  aux_sym_1557 : complexDef_10
  aux_sym_5551 : auxDef_9934
  aux_sym_5147 : eventuallyContinuousExpDef
  aux_sym_3234 : auxDef_12509
  adjunction : AuxNs47
  separation : AuxNs308

end aux_sym_5167.aux_sym_7962
