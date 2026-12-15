import Proofs.LinearRecurrence.LinearRecurrenceNs140CoreArithmeticNs72

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140
open Order CoreArithmeticNs52 Complex

def IsContExistsPred {B : Type} [TopologicalSpace B] (A : TowerConstants B) (x : ℝ → B) (g : A.G) : Prop :=
  ∃ γ : ℝ → A.Z, Continuous γ ∧ (∀ θ, A.π (γ θ) = x θ) ∧ γ (2 * Real.pi) = g • γ 0

def ContStruct6 : Prop := ∀ (B : Type) [TopologicalSpace B] (A : TowerConstants B) (g : A.G),
  (∀ x : ℝ → B, Continuous x → (∀ γ : ℝ → A.Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
      (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = x θ) → γ (2 * Real.pi) = g • γ 0 → IsContExistsPred A x g) ∧
    (Function.Periodic x (2 * Real.pi) → IsContExistsPred A x g → ∀ (ω : ℝ) (n : ℕ), IsContExistsPred A (fun θ => x (ω + n * θ)) (g ^ n))) ∧
  ∀ x : ℝ × ℝ → B, Continuous x → (∀ t, x (2 * Real.pi, t) = x (0, t)) → IsContExistsPred A (fun θ => x (θ, 0)) g →
    IsContExistsPred A (fun θ => x (θ, 1)) g

def ContStruct : Prop := ∀ (B X : Type) [TopologicalSpace B] [TopologicalSpace X] (A : TowerConstants B) (y : X → B),
  Continuous y → ∃ A' : TowerConstants X, ∀ σ, (∀ m, A.CoreArithmeticNs206 (y ∘ σ) (A.IsCoreArithmeticExistsPred350 m) → A'.CoreArithmeticNs206 σ (A'.IsCoreArithmeticExistsPred350 m)) ∧
    ∀ p : Prop, (A.CoreArithmeticNs206 (y ∘ σ) fun g => g = 1 ↔ p) → A'.CoreArithmeticNs206 σ fun g => g = 1 ↔ p

abbrev CoreArithmeticNs3170 (k d : ℕ) : Type := {u : Plane k d // u.CoreArithmeticNs3170}

variable {k d : ℕ}

def CoreArithmeticNs3170.poly_deriv_ne_zero_lem (u : CoreArithmeticNs3170 k d) : ConvexMeasureNs18 d := ⟨u.1.2, u.2.2⟩

open Classical in
def ArtinGaloisNs14.at (R : ArtinGaloisNs14 d) (u : CoreArithmeticNs3170 k d) (O : Set ℂ) : Finset (Fin d) := {i | R.y u.poly_deriv_ne_zero_lem i ∈ O}

def IsSeparableAbsLtPred (R : ArtinGaloisNs14 d) (S : Frame k d) (u : CoreArithmeticNs3170 k d) (ε : Fin d → Sym2 (Fin k)) : Prop := IsCombinatoricsGraphExistsPred4 ε ∧
  (∀ i, ¬(u.1.F (R.y u.poly_deriv_ne_zero_lem i)).Separable) ∧ ∀ a b h v, ConvexMeasureNs1540 u.1 a b h →
    S.M u.1 a b h v = combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h}))

def IsLinearRecurrenceExistsPred38 : Prop := ∀ (k d : ℕ) (R : ArtinGaloisNs14 (d + 2)) (S : Frame k (d + 2)) (u : CoreArithmeticNs3170 k (d + 2)), 0 < k →
  ∃ ε, IsSeparableAbsLtPred R S u ε

structure ArtinGaloisNs206 (k d : ℕ) where
  R : ArtinGaloisNs14 d
  S : Frame k d
  ε : CoreArithmeticNs3170 k d → Fin d → Sym2 (Fin k)
  edges : ∀ u, IsSeparableAbsLtPred R S u (ε u)
  pos : 0 < k
  genus : k ≤ d

def IsContEventuallyPred : Prop := ∀ (k d : ℕ) (Q : ArtinGaloisNs206 k (d + 2)),
  (∀ u, ∀ᶠ u' in 𝓝 u, CoreArithmeticNs3616 (Q.R.K u.poly_deriv_ne_zero_lem u'.poly_deriv_ne_zero_lem) (Q.ε u) (Q.ε u')) ∧ ∀ (x : ℝ → CoreArithmeticNs3170 k (d + 2)) φ,
    Continuous x → ComplexAnalyticNs154 Q.R.K (fun θ => (x θ).poly_deriv_ne_zero_lem) φ → CoreArithmeticNs3616 φ (Q.ε (x 0)) (Q.ε (x (2 * Real.pi)))

def ArtinGaloisNs206.CoreArithmeticClosureNs (Q : ArtinGaloisNs206 k d) (A : TowerConstants (CoreArithmeticNs3170 k d)) (Ω : Set (CoreArithmeticNs3170 k d)) (v : Fin k) : Prop := IsClopen Ω ∧
  ∀ (x : ℝ → CoreArithmeticNs3170 k d) φ g, Continuous x → x 0 ∈ Ω → ComplexAnalyticNs154 Q.R.K (fun θ => (x θ).poly_deriv_ne_zero_lem) φ → IsContExistsPred A x g →
    (g = 1 ↔ ConvexMeasureFixedNs φ (Q.ε (x 0))) ∧ ∀ w (n : ℤ), MatrixLinearNs2764 (Q.ε (x 0)) .univ v w →
      φ w = (coreArithmeticDef_36 .univ ^ (k * n))⁻¹ * w * coreArithmeticDef_36 .univ ^ (k * n) → ∃ b, ∀ t, A.c t (g • b) = A.c t b - n

def IsLinearRecurrenceExistsPred34 : Prop := ∀ (k d : ℕ) (Q : ArtinGaloisNs206 k (d + 2)) (u : CoreArithmeticNs3170 k (d + 2)) (v : Fin k),
  ∃ A Ω, u ∈ Ω ∧ Q.CoreArithmeticClosureNs A Ω v

def ConvexMeasureNs98 (u : Plane k d) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ) : Prop := StrictMono a ∧
  (∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) ∧ ∀ T, ¬(u.F T).Separable ∨ (coeff_le_lem_2 u.2).IsRoot T → ∃ t < L, T = β t

def IsLinearRecurrenceExistsPred : Prop := ∀ (k d : ℕ) (u : Plane k d), 0 < k → ∃ (η : ℝ) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ),
  ConvexMeasureNs98 (Plane.tensorLiouvilleDef_6 (exp (η * I)) u) L a β

def IsWittSubspaceEqPred530 (R : ArtinGaloisNs14 d) (u : CoreArithmeticNs3170 k d) (L : ℕ) (a : ℕ → ℝ) (col : Fin d → ℕ) : Prop :=
  Monotone col ∧ ∀ i, col i < L ∧ (R.y u.poly_deriv_ne_zero_lem i).re ∈ Ioo (a (col i)) (a (col i + 1))

def IsCardAbsIffPred2 : Prop := ∀ (k d : ℕ) (Q : ArtinGaloisNs206 k (d + 2)) (u₀ : Plane k (d + 2)) L a β, ConvexMeasureNs98 u₀ L a β →
  (∀ T, (∀ t < L, T ≠ β t) → u₀.IsWittSubspaceNeZeroPred14 T) ∧ ∃ O ∈ 𝓝 u₀, ∀ u : CoreArithmeticNs3170 k (d + 2), u.1 ∈ O → ∃ col, IsWittSubspaceEqPred530 Q.R u L a col ∧
    ∀ t < L, Finset.card {i | col i = t} = (coeff_le_lem_2 u₀.2).rootMultiplicity (β t) ∧
      u₀.IsCardEventuallyPred2 (β t) (cardDef_74 (Q.ε u) {i | col i = t}) ∧ (u₀.IsWittSubspaceNeZeroPred14 (β t) ↔ ∀ v, Closed2 (Q.ε u) {i | col i = t} v)

def IsContAbsExistsPred : Prop := ∀ (k d : ℕ) (R : ArtinGaloisNs14 d) (x : ℝ → CoreArithmeticNs3170 k d) L (a : ℕ → ℝ) col φ, StrictMono a →
  Continuous x → (∀ θ, ∃ col', IsWittSubspaceEqPred530 R (x θ) L a col') → IsWittSubspaceEqPred530 R (x 0) L a col →
  ComplexAnalyticNs154 R.K (fun θ => (x θ).poly_deriv_ne_zero_lem) φ → ∀ t,
    φ (coreArithmeticDef_36 {i | col i ≤ t}) = coreArithmeticDef_36 {i | col i ≤ t} ∧ φ (coreArithmeticDef_36 {i | col i = t}) = coreArithmeticDef_36 {i | col i = t}

def IsDiffOnDiffMatrixEventuallyPred : Prop := ∀ (k d : ℕ) (u : Plane k d) (O : Set ℂ) (b : ℂ × ℂ → Fin k → ℂ) (e : ℂ × ℂ → ℂ) (c M : ℝ),
  0 < k → IsOpen O → 0 < c → u.CoreArithmeticNs3170 →
  (∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem O, AnalyticAt ℂ b z ∧ ‖b z‖ ≤ M ∧ ‖e z‖ ≤ M ∧ ∀ᶠ z' in 𝓝[u.polynomial_rings_mem_of_has_deriv_deriv_lem univ] z, e z' = e z) →
  (∀ T ∈ O, (u.F T).Separable → c * ‖(coeff_le_lem_2 u.2).eval T‖ ≤
    ‖(Matrix.of fun a a' => ((u.F T).roots.map fun Y => b (T, Y) a * b (T, Y) a').sum).det‖) →
    ∃ f : ℂ → Fin k → ℂ, DifferentiableOn ℂ f O ∧ ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem O, e z = ∑ a, f z.1 a * b z a

def PolynomialRingsNs68 : Prop := ∀ (k d : ℕ) (Q : ArtinGaloisNs206 k (d + 2)) (u : ℂ → Plane k (d + 2)) L a β t b, ContinuousAt u 0 →
  ConvexMeasureNs98 (u 0) L a β → t < L → Plane.IsFrame u (β t) b → (∃ᶠ s in 𝓝 (0 : ℂ), ∃ (w : CoreArithmeticNs3170 k (d + 2)) (col : _), w.1 = u s ∧
    IsWittSubspaceEqPred530 Q.R w L a col ∧ ∀ v, ∀ g ∈ core_arithmetic_prop_lem_12 {i | col i = t}, ∃ n : ℕ,
      combinatoricsGraphDef_16 (Q.ε w) v g = combinatoricsGraphDef_16 (Q.ε w) v (coreArithmeticDef_36 {i | col i = t} ^ n)) →
  ∃ c > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ (u 0).polynomial_rings_mem_of_has_deriv_deriv_lem (ball (β t) r \ {β t}),
    ∀ z' ∈ (u 0).polynomial_rings_mem_of_has_deriv_deriv_lem (ball (β t) r \ {β t}), z'.1 = z.1 →
      z' ∉ connectedComponentIn ((u 0).polynomial_rings_mem_of_has_deriv_deriv_lem (ball (β t) r \ {β t})) z → c ≤ ‖b (0, z') - b (0, z)‖

def IsContAbsEventuallyPred : Prop := ∀ (k d : ℕ) (Q : ArtinGaloisNs206 k (d + 2)) (u : ℂ → Plane k (d + 2)) L a β v, ContinuousAt u 0 →
  ConvexMeasureNs98 (u 0) L a β → ¬Plane.IsLinearRecurrenceEqPred132 u → ∀ᶠ s in 𝓝 (0 : ℂ), ∀ (w : CoreArithmeticNs3170 k (d + 2)) col, w.1 = u s →
    IsWittSubspaceEqPred530 Q.R w L a col → ∃ n t : ℕ, MatrixLinearNs2764 (Q.ε w) .univ v (coreArithmeticDef_36 .univ ^ n * coreArithmeticDef_36 {j | col j ≤ t})

def IsLinearRecurrenceEqPred78 (P : ∀ {k d : ℕ}, TowerConstants (CoreArithmeticNs3170 k d) → Set (CoreArithmeticNs3170 k d) → Prop) : Prop :=
  ∀ (k d : ℕ) (Q : ArtinGaloisNs206 k (d + 2)) A Ω v, Q.CoreArithmeticClosureNs A Ω v → P A Ω

def IsLinearRecurrenceExistsPred10 : Prop := IsLinearRecurrenceEqPred78 fun {k d} A Ω => ∀ u₀ : Plane k d, u₀.PolynomialRingsNs74 → ∃ O ∈ 𝓝 u₀,
  ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 ∈ O) → IsContExistsPred A x g → g = 1

def IsContAbsMemPred4 : Prop := IsLinearRecurrenceEqPred78 fun {k d} A Ω => ∀ (H : ℝ × ℂ → Plane k d) x x' g, Continuous H → (∀ w, (H w).PolynomialRingsNs74) →
  (∀ l, H (2 * Real.pi, l) = H (0, l)) → (∀ θ, {l | ¬(H (θ, l)).CoreArithmeticNs3170}.Finite ∧ (x θ).1 = H (θ, 0) ∧ (x' θ).1 = H (θ, 1)) →
    x 0 ∈ Ω → IsContExistsPred A x g → x' 0 ∈ Ω ∧ IsContExistsPred A x' g

def IsLinearRecurrenceEventuallyPred10 : Prop := IsLinearRecurrenceEqPred78 fun {k d} A Ω => ∀ (u : ℂ → Plane k d) (e : ℤ), AnalyticAt ℂ u 0 → ¬Plane.IsLinearRecurrenceEqPred132 u →
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 = Plane.tensorLiouvilleDef_6 (circleMap 0 r θ ^ e) (u (circleMap 0 r θ))) →
    IsContExistsPred A x g → ∃ b, ∀ t, A.c t (g • b) = A.c t b - e

def IsLinearRecurrenceEventuallyPred8 : Prop := IsLinearRecurrenceEqPred78 fun {k d} A Ω => ∀ u : ℂ → Plane k d, AnalyticAt ℂ u 0 → ¬(u 0).PolynomialRingsNs74 →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).CoreArithmeticNs3170) → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 = u (circleMap 0 r θ)) →
    IsContExistsPred A x g → g ≠ 1

def IsContIffPred2 : Prop := IsLinearRecurrenceEqPred78 fun {k d} A Ω => ∀ (y : ℂ → CoreArithmeticNs3170 k d) N e u,
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω) → Plane.IsModel (fun s => (y s).1) N e u → ¬Plane.IsLinearRecurrenceEqPred132 u →
    A.CoreArithmeticNs206 y (A.IsCoreArithmeticExistsPred350 (-(e / N))) ∧ A.CoreArithmeticNs206 y fun g => g = 1 ↔ e = 0 ∧ (u 0).PolynomialRingsNs74

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
