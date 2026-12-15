import Proofs.LinearRecurrence.MilnorWoodCoreArithmeticNs30

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162

abbrev LinearRecurrenceNs90 (k d n : ℕ) : Type := Plane k d × (Fin n → ℂ × ℂ)

namespace LinearRecurrenceNs90
variable {k d n : ℕ} (u : LinearRecurrenceNs90 k d n)

def tensorLiouvilleDef_6 (κ : ℂ) (u : LinearRecurrenceNs90 k d n) : LinearRecurrenceNs90 k d n :=
  (Plane.tensorLiouvilleDef_6 κ u.1, fun i => (κ ^ k * (u.2 i).1, κ ^ (k + 1) * (u.2 i).2))

def PolynomialRingsNs74 : Prop := u.1.PolynomialRingsNs74 ∧ Function.Injective u.2

def CoreArithmeticNs3170 : Prop := u.1.CoreArithmeticNs3170 ∧ (∀ i, u.2 i ∈ u.1.polynomial_rings_mem_of_has_deriv_deriv_lem univ) ∧ Function.Injective fun i => (u.2 i).1

def General : Prop := u.1.PolynomialRingsNs74 → ∀ i, (u.1.F (u.2 i).1).Separable

def IsLinearRecurrenceEqPred132 (u : ℂ → LinearRecurrenceNs90 k d n) : Prop := Plane.IsLinearRecurrenceEqPred132 (fun s => (u s).1) ∧ ∀ i, ¬(u 0).1.IsWittSubspaceNeZeroPred14 ((u 0).2 i).1

def IsModel (y : ℂ → LinearRecurrenceNs90 k d n) (N : ℕ) (e : ℤ) (u : ℂ → LinearRecurrenceNs90 k d n) : Prop := 0 < N ∧ AnalyticAt ℂ u 0 ∧
  (u 0).General ∧ ¬IsLinearRecurrenceEqPred132 u ∧ ∃ H : ℂ × ℂ → LinearRecurrenceNs90 k d n, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    (∀ l, ContinuousAt H (s, l) ∧ (H (s, l)).PolynomialRingsNs74) ∧ {l | ¬(H (s, l)).CoreArithmeticNs3170}.Finite ∧ H (s, 0) = y (s ^ N) ∧
      H (s, 1) = tensorLiouvilleDef_6 (s ^ e) (u s) ∧ (u s).CoreArithmeticNs3170

end LinearRecurrenceNs90

def IsLinearRecurrencePropPred6 {X : Type} [TopologicalSpace X] {m k d n : ℕ} (U : MatrixLinearNs626 X m) (y : X → LinearRecurrenceNs90 k d n)
    (ψ θ : X → ℝ) : Prop := ∀ σ, U.IsMvpolyPolyCoeffEqZeroPred2 σ →
  (∃ N e u, LinearRecurrenceNs90.IsModel (y ∘ σ) N e u ∧ IsLogNormAbsEventuallyPred σ ψ (e / N) ∧ (e = 0 → (u 0).PolynomialRingsNs74 → IsLogNormAbsEventuallyPred σ θ 0)) ∧
  (IsLogNormAbsEventuallyPred σ θ 0 → ∃ N u, LinearRecurrenceNs90.IsModel (y ∘ σ) N 0 u ∧ (u 0).PolynomialRingsNs74)

def IsContExistsPred22 : Prop := ∀ (m k d n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X m)
  (y : X → LinearRecurrenceNs90 k (d + 2) n) (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y →
  (∀ x, (y x).CoreArithmeticNs3170) → IsLinearRecurrencePropPred6 U y ψ θ → ∃ A : TowerConstants X, A.MatrixLinearStruct6 U ψ ∧ A.IsCoreArithmeticIffPred86 U θ

end Arithmetic2.MilnorWood.CoreArithmeticNs2162
