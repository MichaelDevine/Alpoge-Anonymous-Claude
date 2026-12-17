import Proofs.MvPolynomial.MvpolyLaurentLocalRing
import Proofs.Measure.MeasureIntegralMvpoly7

noncomputable section

open Set Filter Topology Metric

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs32
open AuxNs3968 (small ringHomDef_49)
open aux_sym_3661 (aux_sym_14 aux_sym_233 polyMatrixComplexDef_2)

def auxDef_11617 {X ι : Type} [TopologicalSpace X] (U : aux_sym_2191 X 1) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (E : ℕ) :
    Prop := ∀ (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), U.mvpolyComplexContinuousDef β e σ r →
  ∃ b v : Fin k → ℝ, ∑ i, v i ≤ E * ∑ i, b i ∧ ∀ i, 0 ≤ v i ∧ complexEventuallyNhdsDef_13 (σ i) ψ (-b i) ∧
    ∀ p, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖c p (σ i s)‖ * ‖s‖ ^ (wt p * (b i + v i)) ≤ M

def auxDef_13690 : Prop := ∀ (g n : ℕ) (M M' : ℂ → aux_sym_126 ℂ g n) (μ : ℂ → ℂˣ) (r : ℝ) (i : Fin n) (j : ℕ), 0 < g → 0 < r →
  (∀ p, DifferentiableOn ℂ (fun s => (M' s).aux_sym_201 p) (ball 0 r)) →
  (∀ s ∈ ball (0 : ℂ) r, (M' s).aux_sym_7455 = (M' 0).aux_sym_7455 ∧ (M' s).AuxNs91) →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (M s).AuxNs2025 (M 0).aux_sym_7455 ∧ ∃ Φ, (M s).AuxNs199 (M' s) (μ s) Φ) →
    ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(μ s * aux_sym_14 (M' s).toAuxStruct209 (M 0).toAuxStruct209) ^ j * (M s).val i j‖ ≤ B

def sumDef_17 : Prop := ∀ (g n N : ℕ) (e : ℤ) (M M' : ℂ → aux_sym_126 ℂ g n), 0 < g → AuxNs6188 M N e M' →
  (∀ s, (M s).AuxNs2025 (M 0).aux_sym_7455 ∧ IsIntegrallyClosed (M s).ring) → ∃ v ≥ (0 : ℝ),
    (∀ p : AuxNs73 n, ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(M s).aux_sym_201 p‖ * ‖s‖ ^ (p.aux_sym_257.toNat * (e / N + v)) ≤ B) ∧
    ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ H, polyMatrixComplexDef_2 (M s).toAuxStruct209 H →
      c * ‖s‖ ^ (2 * ((∑ a, aux_sym_233 (M 0).toAuxStruct209 a : ℕ) * (e / N) - v)) ≤ H.det.re

def AuxNs6362 : Prop := ∀ (g n : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X 1)
  (M : X → aux_sym_126 ℂ g n) (ψ : X → ℝ), 0 < g → U.mvpolyEvalDef_9 → (∀ p, U.AuxNs3221 fun x => (M x).aux_sym_201 p) →
  (∀ x, (M x).AuxNs2025 S₀ ∧ IsIntegrallyClosed (M x).ring) →
  (∀ σ, U.auxDef_9398 σ → ∃ N e M', AuxNs6188 (M ∘ σ) N e M' ∧ complexEventuallyNhdsDef_13 σ ψ (-e / N)) →
    auxDef_11617 U ψ (fun p x => (M x).aux_sym_201 p) (fun p => p.aux_sym_257.toNat) (∑ i ∈ S₀, i)

def aux_sym_6058 : Prop := ∀ (k W E : ℕ) (X ι : Type) [TopologicalSpace X] (U : aux_sym_2191 X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ)
  (wt : ι → ℕ) (P : Finset ι), U.auxDef_10289 → U.AuxNs627 ψ → (∀ p, U.AuxNs3221 (c p)) → 0 < W → (∀ p ∈ P, wt p ∣ W) →
  (∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0) → (∀ C : aux_sym_2191 X 1, C.mvpolyEvalDef_9 → (∀ f, U.AuxNs3221 f → C.AuxNs3221 f) →
    (∀ σ, C.auxDef_9398 σ → U.auxDef_9398 σ) → auxDef_11617 C ψ c wt E) → ∀ ε > (0 : ℝ),
      U.aux_sym_7037 ((W * (1 + E)) • ψ - (fun x => Real.log (∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p)))) + ε • U.α)

def auxDef_10516 : Prop := ∀ (E : ℕ) (X ι : Type) [TopologicalSpace X] (U : aux_sym_2191 X 1) (ψ : X → ℝ) (c : ι → X → ℂ)
  (wt : ι → ℕ), U.auxDef_10289 → (∀ p, U.AuxNs3221 (c p)) → auxDef_11617 U ψ c wt E → U.Le ψ 0 →
    ∀ p, ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, c p x = c p x'

structure AuxStruct306 : Prop where
  blocks : aux_sym_3661.AuxStruct306
  aux_sym_6879 : aux_sym_3661.aux_decl_748
  aux_sym_3381 : aux_sym_3661.sum_aux_7
  aux_sym_9698 : aux_sym_3661.detComplexEventuallyDef
  aux_sym_10641 : aux_sym_3661.AuxNs1022
  aux_sym_1575 : aux_sym_3661.matrixDetComplexDef_74
  positive : aux_sym_3661.aux_sym_368
  aux_sym_9999 : aux_sym_3661.complexFinsetDef_3
  aux_sym_7213 : ringHomDef_49
  points : aux_decl_999

def auxDef_10576 : Prop := AuxStruct306 → auxDef_13690

def auxDef_3788 : Prop := AuxStruct306 → auxDef_13690 → sumDef_17

def auxDef_13666 : Prop := AuxNs263 → AuxStruct306 → sumDef_17 → AuxNs6362

def auxDef_14100 : Prop := AuxNs263 → AuxStruct306 → aux_sym_6058

def auxDef_13609 : Prop := AuxNs263 → auxDef_10516

def auxDef_5625 : Prop := AuxNs263 → AuxStruct306 → AuxNs6362 → aux_sym_6058 → auxDef_10516 → complexLogFinsetDef

structure AuxNs5867 : Prop where
  aux_sym_4085 : auxDef_10576
  aux_sym_7799 : auxDef_3788
  aux_sym_5624 : auxDef_13666
  aux_sym_7269 : auxDef_14100
  constant : auxDef_13609
  aux_sym_1613 : auxDef_5625

theorem AuxNs5867.top (s : AuxNs5867) (l : AuxNs263) (e : AuxStruct306) :
    complexLogFinsetDef := by
  have aux_sym_4085 := s.aux_sym_4085 e
  have aux_sym_7799 := s.aux_sym_7799 e aux_sym_4085
  have aux_sym_5624 := s.aux_sym_5624 l e aux_sym_7799
  have aux_sym_7269 := s.aux_sym_7269 l e
  have constant := s.constant l
  have aux_sym_1613 := s.aux_sym_1613 l e aux_sym_5624 aux_sym_7269 constant
  exact aux_sym_1613

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs32
