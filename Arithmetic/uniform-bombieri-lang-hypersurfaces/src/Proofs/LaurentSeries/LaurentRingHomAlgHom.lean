import Proofs.LaurentSeries.LaurentMatrixDetDefs
import Proofs.Topology.SubgroupComplexEventuallyDefs

noncomputable section

open Metric Set Filter Topology
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968

variable {X : Type} {n g : ℕ}

def AuxStruct209.auxDef_101 {R : Type} [CommRing R] (C : AuxStruct209 R g) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  Function.Injective ρ → IsIntegrallyClosed (C.map ρ).ring

def AuxNs6188 (C : ℂ → AuxStruct209 ℂ g) (N : ℕ) (e : ℤ) (C' : ℂ → AuxStruct209 ℂ g) : Prop := 0 < N ∧ ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C' s).c j w) (ball 0 r)) ∧
  (∀ s ∈ ball (0 : ℂ) r, (C' s).aux_sym_7455 = (C' 0).aux_sym_7455 ∧ (C' s).AuxNs91) ∧ ∃ Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩,
    (∀ j l, ContinuousOn (fun s => (Φ s ((C (s ^ N)).f j)).coeff l) (ball 0 r \ {0})) ∧
    ∀ s : ℂˣ, ‖(s : ℂ)‖ < r → (C (s ^ N)).AuxNs199 (C' s) (s ^ e) (Φ s)

def auxDef_475 [TopologicalSpace X] (U : aux_sym_2191 X n) (C : X → AuxStruct209 ℂ g) (ψ θ : X → ℝ) : Prop := ∀ σ, U.auxDef_9398 σ →
  (∃ N e C', AuxNs6188 (C ∘ σ) N e C' ∧ ¬ (C' 0).aux_sym_9380 ∧ complexEventuallyNhdsDef_13 σ ψ (-e / N) ∧
    (e = 0 → IsIntegrallyClosed (C' 0).ring → complexEventuallyNhdsDef_13 σ θ 0)) ∧
  (complexEventuallyNhdsDef_13 σ θ 0 → ∃ N C', AuxNs6188 (C ∘ σ) N 0 C' ∧ IsIntegrallyClosed (C' 0).ring)

def ringHomComplexContinuousDef : Prop := ∀ (g : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R] (C : AuxStruct209 R g),
  0 < g → C.AuxNs91 → C.auxDef_101 → ∃ h ≠ (0 : R), ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n)
    (ρ : X → R →+* ℂ) (ψ θ : X → ℝ), (∀ a, Continuous fun x => ρ x a) → (∀ x, ρ x h ≠ 0) → IsPreconnected U.Ω →
    auxDef_475 U (fun x => C.map (ρ x)) ψ θ → ∃ A : AuxStruct14 X, A.auxDef_70 U ψ ∧ A.auxDef_11063 U θ

end aux_sym_5167.aux_sym_7962.AuxNs3968
