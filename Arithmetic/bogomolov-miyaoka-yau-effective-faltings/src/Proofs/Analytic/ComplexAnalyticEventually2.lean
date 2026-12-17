import Proofs.MvPolynomial.MvpolyPolyMatrix97

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.AuxNs3697

abbrev AuxNs3673 (k d n : ℕ) : Type := AuxNs1909 k d × (Fin n → ℂ × ℂ)

namespace AuxNs3673
variable {k d n : ℕ} (u : AuxNs3673 k d n)

def aux_sym_226 (κ : ℂ) (u : AuxNs3673 k d n) : AuxNs3673 k d n :=
  (AuxNs1909.aux_sym_226 κ u.1, fun i => (κ ^ k * (u.2 i).1, κ ^ (k + 1) * (u.2 i).2))

def AuxNs285 : Prop := u.1.AuxNs285 ∧ Function.Injective u.2

def aux_sym_8606 : Prop := u.1.aux_sym_8606 ∧ (∀ i, u.2 i ∈ u.1.aux_sym_5632 univ) ∧ Function.Injective fun i => (u.2 i).1

def AuxNs1889 : Prop := u.1.AuxNs285 → ∀ i, (u.1.F (u.2 i).1).Separable

def complexDef_341 (u : ℂ → AuxNs3673 k d n) : Prop := AuxNs1909.complexDef_341 (fun s => (u s).1) ∧ ∀ i, ¬(u 0).1.auxDef_3065 ((u 0).2 i).1

def AuxNs6188 (y : ℂ → AuxNs3673 k d n) (N : ℕ) (e : ℤ) (u : ℂ → AuxNs3673 k d n) : Prop := 0 < N ∧ AnalyticAt ℂ u 0 ∧
  (u 0).AuxNs1889 ∧ ¬complexDef_341 u ∧ ∃ H : ℂ × ℂ → AuxNs3673 k d n, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    (∀ l, ContinuousAt H (s, l) ∧ (H (s, l)).AuxNs285) ∧ {l | ¬(H (s, l)).aux_sym_8606}.Finite ∧ H (s, 0) = y (s ^ N) ∧
      H (s, 1) = aux_sym_226 (s ^ e) (u s) ∧ (u s).aux_sym_8606

end AuxNs3673

def auxDef_13969 {X : Type} [TopologicalSpace X] {m k d n : ℕ} (U : aux_sym_2191 X m) (y : X → AuxNs3673 k d n)
    (ψ θ : X → ℝ) : Prop := ∀ σ, U.auxDef_9398 σ →
  (∃ N e u, AuxNs3673.AuxNs6188 (y ∘ σ) N e u ∧ complexEventuallyNhdsDef_13 σ ψ (e / N) ∧ (e = 0 → (u 0).AuxNs285 → complexEventuallyNhdsDef_13 σ θ 0)) ∧
  (complexEventuallyNhdsDef_13 σ θ 0 → ∃ N u, AuxNs3673.AuxNs6188 (y ∘ σ) N 0 u ∧ (u 0).AuxNs285)

def continuousDef_20 : Prop := ∀ (m k d n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X m)
  (y : X → AuxNs3673 k (d + 2) n) (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y →
  (∀ x, (y x).aux_sym_8606) → auxDef_13969 U y ψ θ → ∃ A : AuxStruct14 X, A.auxDef_70 U ψ ∧ A.auxDef_11063 U θ

end aux_sym_5167.aux_sym_7962.AuxNs3697
