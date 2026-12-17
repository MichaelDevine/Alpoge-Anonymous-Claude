import Proofs.MvPolynomial.MvpolyPolyMatrix97

noncomputable section

namespace aux_sym_5167.aux_sym_7962

def aux_sym_2191.auxDef_1479 {X : Type} [TopologicalSpace X] {n k d : ℕ} (U : aux_sym_2191 X n) (y : X → AuxNs1909 k d)
    (ψ θ : X → ℝ) : Prop := ∀ σ, U.auxDef_9398 σ →
  (∃ N e u, AuxNs1909.AuxNs6188 (y ∘ σ) N e u ∧ ¬AuxNs1909.complexDef_341 u ∧ complexEventuallyNhdsDef_13 σ ψ (e / N) ∧
    (e = 0 → (u 0).AuxNs285 → complexEventuallyNhdsDef_13 σ θ 0)) ∧
  (complexEventuallyNhdsDef_13 σ θ 0 → ∃ N u, AuxNs1909.AuxNs6188 (y ∘ σ) N 0 u ∧ ¬AuxNs1909.complexDef_341 u ∧ (u 0).AuxNs285)

def continuousDef_8 : Prop := ∀ (n k d : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n)
  (y : X → AuxNs1909 k (d + 2)) (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y → (∀ x, (y x).aux_sym_8606) →
    U.auxDef_1479 y ψ θ → ∃ A : AuxStruct14 X, A.auxDef_70 U ψ ∧ A.auxDef_11063 U θ

end aux_sym_5167.aux_sym_7962
