import Proofs.Measure.MeasurableMeasureIntegralDefs6

noncomputable section

open MvPolynomial aux_sym_4033

namespace aux_sym_7646

def auxDef_5676 {σ : AuxNs38} {A J' : Type} [CommRing A] (G' : J' → aux_sym_123 σ.N' A) (P P₂ : AuxNs4935 σ A) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) x, aux_sym_7508 (gen G') φ x → ∀ β β', eval₂ φ x (P.h β) ≠ 0 → eval₂ φ x (P₂.h β') ≠ 0 →
    ∀ w, (∀ a, w a ∈ aux_decl_207 (gen G') φ x) → P₂.aux_sym_198 φ β' x w = P.aux_sym_198 φ β x w

def complexNormDef_21 {σ : AuxNs38} (J : Type) {J' : Type} (ϑ : complexDef_8 σ J') : Prop := complexDef_330 J J' fun p U _ G' P =>
  ∀ (G₂ : (Fin p → ℂ) → J → aux_sym_7951 σ.N) P₂, AuxNs151 U G₂ G' P₂ → (∀ y ∈ U, auxDef_5676 (G' y) (P y) (P₂ y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), ‖aux_sym_333 ϑ G' P₂ y v‖ = ‖aux_sym_333 ϑ G' P y v‖

def complexDef_233 : Prop := ∀ N n d : ℕ, ∃ u u' : ℕ, ∀ (σ : AuxNs38) (J J' : Type) [Fintype J] [Fintype J'], σ.N = N → σ.n = n →
  σ.d = d → ∃ (c : ℝ) (θ : aux_sym_318 σ.N' J') (ϑ : complexDef_8 σ J') (ν : (J' → aux_sym_7951 σ.N') → AuxNs4935 σ ℂ → ℝ),
    ComplexNormStruct3 (σ.r * σ.n) σ.d' 0 0 c θ ∧ MeasurableIntegralMatrixStruct J u u' θ ϑ ν ∧ complexNormDef_21 J ϑ

end aux_sym_7646
