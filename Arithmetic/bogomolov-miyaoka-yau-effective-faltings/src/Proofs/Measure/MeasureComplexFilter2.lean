import Proofs.Topology.SubgroupComplexEventuallyDefs

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace aux_sym_5167.aux_sym_7962
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} {n : ℕ}

def aux_sym_2191.aux_sym_4646 (U : aux_sym_2191 X n) (ψ κ : X → ℝ) (v : ℤ × ℤ × ℤ) : X → ℝ :=
  (v.1 : ℝ) • U.α + (v.2.1 : ℝ) • ψ + (v.2.2 : ℝ) • κ

variable [TopologicalSpace X]

def aux_sym_2191.AuxNs124 (U : aux_sym_2191 X n) (Λ : X → ℝ) (c : ℕ) : Prop := ∀ (k r : ℕ) (σ : Fin r → X → ℂ), 0 < k →
  (∀ i, σ i ∈ U.aux_decl_379 ((k : ℝ) • Λ)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω, ∃ f, U.aux_sym_8435 f ∧
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (Λ x + c * U.α x)) ∧ aux_sym_273 σ x₀ ^ (k : ℝ)⁻¹ * Real.exp (c * U.α x₀) ≤ ‖f x₀‖ ^ 2

structure AuxStruct14.aux_decl_860 (A : AuxStruct14 X) (U : aux_sym_2191 X n) (ψ κ θ : X → ℝ) (m : ℕ) : Prop where
  aux_sym_645 : U.auxDef_10289
  pos : 0 < m
  bound : A.AuxNs203 U ψ
  fld_2996 : A.continuousDef_28 U
  aux_sym_9253 : A.auxDef_1181 U θ
  free : ∃ c : ℕ, U.AuxNs670 (κ + (c : ℝ) • U.α) ∧ U.AuxNs670 ((m : ℝ) • ψ + (c : ℝ) • U.α)
  boundary : U.AuxNs179 θ ∧ U.Le 0 θ
  finite : ∀ ε > (0 : ℝ), U.aux_sym_127 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤
  aux_sym_889 : ∀ v, A.auxDef_10442 U κ (U.aux_sym_4646 ((m : ℝ) • ψ) κ v)
  exact : ∃ c : ℕ, ∀ v, U.AuxNs124 (U.aux_sym_4646 ((m : ℝ) • ψ) κ v) c

def auxDef_11865 : Prop := ∀ (n m : ℕ) (X : Type) [TopologicalSpace X] (A : AuxStruct14 X) (U : aux_sym_2191 X (n + 1))
  (ψ κ θ : X → ℝ), A.aux_decl_860 U ψ κ θ m → ∀ ε > (0 : ℝ), U.aux_sym_7037 (κ - ψ + ε • U.α)

end aux_sym_5167.aux_sym_7962
