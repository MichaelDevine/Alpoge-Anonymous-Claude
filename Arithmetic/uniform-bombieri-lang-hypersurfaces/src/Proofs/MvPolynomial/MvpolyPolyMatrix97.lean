import Proofs.Topology.SubgroupComplexEventuallyDefs

noncomputable section

open Set Filter Topology Metric Polynomial

namespace aux_sym_5167.aux_sym_7962

abbrev AuxStruct7 (k : ℕ) : Type := {p : Fin (k + 1) × Fin k // p.1 * k + p.2 * (k + 1) < k * (k + 1)}

abbrev AuxNs1909 (k d : ℕ) : Type := (AuxStruct7 k → ℂ) × (Fin d → ℂ)

def aux_decl_332 {d : ℕ} (b : Fin d → ℂ) : ℂ[X] := X ^ d + ∑ i : Fin d, C (b i) * X ^ (i : ℕ)

namespace AuxNs1909
variable {k d : ℕ} (u : AuxNs1909 k d)

def F (T : ℂ) : ℂ[X] := X ^ k - C (T ^ (k + 1)) + ∑ p : AuxStruct7 k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

def aux_sym_226 (κ : ℂ) (u : AuxNs1909 k d) : AuxNs1909 k d :=
  (fun p => κ ^ (k * (k + 1) - (p.1.1 * k + p.1.2 * (k + 1))) * u.1 p, fun i => κ ^ (k * (d - i)) * u.2 i)

def aux_sym_5632 (O : Set ℂ) : Set (ℂ × ℂ) := {z | z.1 ∈ O ∧ (u.F z.1).Separable ∧ (u.F z.1).IsRoot z.2}

def complexEventuallyNhdsDef_29 (β : ℂ) (n : ℕ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), Nat.card (ConnectedComponents (u.aux_sym_5632 (ball β r \ {β}))) = n

def auxDef_3065 (β : ℂ) : Prop := ∃ n, u.complexEventuallyNhdsDef_29 β n ∧ (aux_decl_332 u.2).rootMultiplicity β + n = k

def AuxNs285 : Prop := ∀ β, u.auxDef_3065 β

def aux_sym_8606 : Prop := u.AuxNs285 ∧ (aux_decl_332 u.2).Separable

def AuxNs564 (u : ℂ → AuxNs1909 k d) (β : ℂ) (b : ℂ × ℂ × ℂ → Fin k → ℂ) : Prop := ∃ χ : ℂ × ℂ → ℂ,
  ContinuousAt χ (0, β) ∧ χ (0, β) ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ z ∈ (u s).aux_sym_5632 univ, AnalyticAt ℂ b (s, z)) ∧
    (∃ M, ∀ z ∈ (u s).aux_sym_5632 (ball β 1), ‖b (s, z)‖ ≤ M) ∧ ∀ T, ((u s).F T).Separable →
      (Matrix.of fun a a' => (((u s).F T).roots.map fun Y => b (s, T, Y) a * b (s, T, Y) a').sum).det =
        (aux_decl_332 (u s).2).eval T * χ (s, T) ^ 2

def complexDef_341 (u : ℂ → AuxNs1909 k d) : Prop := ∃ β n, (∀ β' ≠ β, (u 0).auxDef_3065 β') ∧ (u 0).complexEventuallyNhdsDef_29 β n ∧
  (aux_decl_332 (u 0).2).rootMultiplicity β + n = d + 1 ∧ ∀ b, AuxNs564 u β b → ∃ c > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ z ∈ (u 0).aux_sym_5632 (ball β r \ {β}), ∀ z' ∈ (u 0).aux_sym_5632 (ball β r \ {β}), z'.1 = z.1 →
      z' ∉ connectedComponentIn ((u 0).aux_sym_5632 (ball β r \ {β})) z → c ≤ ‖b (0, z') - b (0, z)‖

def AuxNs6188 (y : ℂ → AuxNs1909 k d) (N : ℕ) (e : ℤ) (u : ℂ → AuxNs1909 k d) : Prop := 0 < N ∧ AnalyticAt ℂ u 0 ∧
  ∃ H : ℂ × ℂ → AuxNs1909 k d, ∀ᶠ s in 𝓝[≠] (0 : ℂ), (∀ l, ContinuousAt H (s, l) ∧ (H (s, l)).AuxNs285) ∧
    {l | ¬(H (s, l)).aux_sym_8606}.Finite ∧ H (s, 0) = y (s ^ N) ∧ H (s, 1) = aux_sym_226 (s ^ e) (u s) ∧ (u s).aux_sym_8606

end AuxNs1909

def aux_sym_2191.auxDef_475 {X : Type} [TopologicalSpace X] {n k d : ℕ} (U : aux_sym_2191 X n) (y : X → AuxNs1909 k d) (ψ θ : X → ℝ) :
    Prop := ∀ σ, U.auxDef_9398 σ → ∃ N e u, AuxNs1909.AuxNs6188 (y ∘ σ) N e u ∧ ¬AuxNs1909.complexDef_341 u ∧ complexEventuallyNhdsDef_13 σ ψ (e / N) ∧
      (complexEventuallyNhdsDef_13 σ θ 0 ↔ e = 0 ∧ (u 0).AuxNs285)

def mvpolyComplexEventuallyDef_5 : Prop := ∀ (k d : ℕ) (u : AuxNs1909 k d) (X : Type) [TopologicalSpace X] (C : aux_sym_2191 X 1) (f : X → ℂ)
  (l : ℕ) (β : Fin l → Option ℂ) (e : Fin l → ℕ) (σ : Fin l → ℂ → X) (r : ℝ), 0 < k → C.mvpolyEvalDef_9 → C.mvpolyComplexContinuousDef β e σ r →
  ContinuousOn f C.Ω → (∀ᶠ T in cofinite, BijOn f (C.aux_sym_124 fun _ => T) ((u.F T).rootSet ℂ)) → ∀ b,
    u.complexEventuallyNhdsDef_29 b (if MvPolynomial.eval (fun _ => b) C.Δ = 0 then Finset.card {i | β i = some b} else k)

def continuousDef_7 : Prop := ∀ (n k d : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n) (y : X → AuxNs1909 k (d + 2))
  (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y → (∀ x, (y x).aux_sym_8606) → U.auxDef_475 y ψ θ →
    ∃ A : AuxStruct14 X, A.auxDef_70 U ψ ∧ A.auxDef_11063 U θ

end aux_sym_5167.aux_sym_7962
