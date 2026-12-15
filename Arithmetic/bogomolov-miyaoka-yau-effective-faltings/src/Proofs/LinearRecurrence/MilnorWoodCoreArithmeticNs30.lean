import Proofs.CoreArithmetic.MilnorWoodTowerConstants

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic2.MilnorWood

abbrev CoreArithmeticNs30 (k : ℕ) : Type := {p : Fin (k + 1) × Fin k // p.1 * k + p.2 * (k + 1) < k * (k + 1)}

abbrev Plane (k d : ℕ) : Type := (CoreArithmeticNs30 k → ℂ) × (Fin d → ℂ)

def coeff_le_lem_2 {d : ℕ} (b : Fin d → ℂ) : ℂ[X] := X ^ d + ∑ i : Fin d, C (b i) * X ^ (i : ℕ)

namespace Plane
variable {k d : ℕ} (u : Plane k d)

def F (T : ℂ) : ℂ[X] := X ^ k - C (T ^ (k + 1)) + ∑ p : CoreArithmeticNs30 k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

def tensorLiouvilleDef_6 (κ : ℂ) (u : Plane k d) : Plane k d :=
  (fun p => κ ^ (k * (k + 1) - (p.1.1 * k + p.1.2 * (k + 1))) * u.1 p, fun i => κ ^ (k * (d - i)) * u.2 i)

def polynomial_rings_mem_of_has_deriv_deriv_lem (O : Set ℂ) : Set (ℂ × ℂ) := {z | z.1 ∈ O ∧ (u.F z.1).Separable ∧ (u.F z.1).IsRoot z.2}

def IsCardEventuallyPred2 (β : ℂ) (n : ℕ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), Nat.card (ConnectedComponents (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}))) = n

def IsWittSubspaceNeZeroPred14 (β : ℂ) : Prop := ∃ n, u.IsCardEventuallyPred2 β n ∧ (coeff_le_lem_2 u.2).rootMultiplicity β + n = k

def PolynomialRingsNs74 : Prop := ∀ β, u.IsWittSubspaceNeZeroPred14 β

def CoreArithmeticNs3170 : Prop := u.PolynomialRingsNs74 ∧ (coeff_le_lem_2 u.2).Separable

def IsFrame (u : ℂ → Plane k d) (β : ℂ) (b : ℂ × ℂ × ℂ → Fin k → ℂ) : Prop := ∃ χ : ℂ × ℂ → ℂ,
  ContinuousAt χ (0, β) ∧ χ (0, β) ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ z ∈ (u s).polynomial_rings_mem_of_has_deriv_deriv_lem univ, AnalyticAt ℂ b (s, z)) ∧
    (∃ M, ∀ z ∈ (u s).polynomial_rings_mem_of_has_deriv_deriv_lem (ball β 1), ‖b (s, z)‖ ≤ M) ∧ ∀ T, ((u s).F T).Separable →
      (Matrix.of fun a a' => (((u s).F T).roots.map fun Y => b (s, T, Y) a * b (s, T, Y) a').sum).det =
        (coeff_le_lem_2 (u s).2).eval T * χ (s, T) ^ 2

def IsLinearRecurrenceEqPred132 (u : ℂ → Plane k d) : Prop := ∃ β n, (∀ β' ≠ β, (u 0).IsWittSubspaceNeZeroPred14 β') ∧ (u 0).IsCardEventuallyPred2 β n ∧
  (coeff_le_lem_2 (u 0).2).rootMultiplicity β + n = d + 1 ∧ ∀ b, IsFrame u β b → ∃ c > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ z ∈ (u 0).polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}), ∀ z' ∈ (u 0).polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}), z'.1 = z.1 →
      z' ∉ connectedComponentIn ((u 0).polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β})) z → c ≤ ‖b (0, z') - b (0, z)‖

def IsModel (y : ℂ → Plane k d) (N : ℕ) (e : ℤ) (u : ℂ → Plane k d) : Prop := 0 < N ∧ AnalyticAt ℂ u 0 ∧
  ∃ H : ℂ × ℂ → Plane k d, ∀ᶠ s in 𝓝[≠] (0 : ℂ), (∀ l, ContinuousAt H (s, l) ∧ (H (s, l)).PolynomialRingsNs74) ∧
    {l | ¬(H (s, l)).CoreArithmeticNs3170}.Finite ∧ H (s, 0) = y (s ^ N) ∧ H (s, 1) = tensorLiouvilleDef_6 (s ^ e) (u s) ∧ (u s).CoreArithmeticNs3170

end Plane

def MatrixLinearNs626.IsCoreArithmeticExistsPred28 {X : Type} [TopologicalSpace X] {n k d : ℕ} (U : MatrixLinearNs626 X n) (y : X → Plane k d) (ψ θ : X → ℝ) :
    Prop := ∀ σ, U.IsMvpolyPolyCoeffEqZeroPred2 σ → ∃ N e u, Plane.IsModel (y ∘ σ) N e u ∧ ¬Plane.IsLinearRecurrenceEqPred132 u ∧ IsLogNormAbsEventuallyPred σ ψ (e / N) ∧
      (IsLogNormAbsEventuallyPred σ θ 0 ↔ e = 0 ∧ (u 0).PolynomialRingsNs74)

def IsMvpolyPolyContEventuallyPred2 : Prop := ∀ (k d : ℕ) (u : Plane k d) (X : Type) [TopologicalSpace X] (C : MatrixLinearNs626 X 1) (f : X → ℂ)
  (l : ℕ) (β : Fin l → Option ℂ) (e : Fin l → ℕ) (σ : Fin l → ℂ → X) (r : ℝ), 0 < k → C.IsMvpolyPolyAbsNeZeroPred2 → C.IsConvexMeasurePropPred2 β e σ r →
  ContinuousOn f C.Ω → (∀ᶠ T in cofinite, BijOn f (C.abs_le_lem_6 fun _ => T) ((u.F T).rootSet ℂ)) → ∀ b,
    u.IsCardEventuallyPred2 b (if MvPolynomial.eval (fun _ => b) C.Δ = 0 then Finset.card {i | β i = some b} else k)

def IsContExistsPred6 : Prop := ∀ (n k d : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (y : X → Plane k (d + 2))
  (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y → (∀ x, (y x).CoreArithmeticNs3170) → U.IsCoreArithmeticExistsPred28 y ψ θ →
    ∃ A : TowerConstants X, A.MatrixLinearStruct6 U ψ ∧ A.IsCoreArithmeticIffPred86 U θ

end Arithmetic2.MilnorWood
