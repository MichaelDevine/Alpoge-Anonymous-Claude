import Proofs.CoreArithmetic.CoreArithmeticNs2162CoreArithmeticExistsPart2
import Proofs.LinearRecurrence.CoreArithmeticNs2162LinearRecurrenceNs90
import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162
open Order CoreArithmeticNs52 LinearRecurrenceNs140 Complex

variable {k d n : ℕ}

def coreArithmeticDef_2378 (D : ℕ) (u : LinearRecurrenceNs90 k d n) (i : Fin D) : ℂ := (coeff_le_lem_2 u.1.2 * ∏ i, (X - C (u.2 i).1)).coeff i

abbrev ConvexMeasureNs1206 (k d n : ℕ) : Type := {u : LinearRecurrenceNs90 k d n // u.CoreArithmeticNs3170}

def ConvexMeasureNs1206.polynomial_rings_mem_of_has_deriv_deriv_lem (u : ConvexMeasureNs1206 k d n) : LinearRecurrenceNs140.CoreArithmeticNs3170 k d := ⟨u.1.1, u.2.1⟩

def IsTendstoEqPred6 (S : Frame k d) (u : Plane k d) (z : ℂ × ℂ) (v : Fin k) : Prop :=
  Tendsto (fun b => S.Y v (u, b, z.1.im)) (𝓝[>] z.1.re) (𝓝 z.2)

def IsAnalyticSeparableProdLtPred : Prop := ∀ k d n D : ℕ, 0 < k → D = d + n → AnalyticOnNhd ℂ (coreArithmeticDef_2378 D : LinearRecurrenceNs90 k d n → _) univ ∧
  ∀ u : LinearRecurrenceNs90 k d n, coeff_le_lem_2 (coreArithmeticDef_2378 D u) = coeff_le_lem_2 u.1.2 * ∏ i, (X - C (u.2 i).1) ∧ (u.CoreArithmeticNs3170 → (coeff_le_lem_2 (coreArithmeticDef_2378 D u)).Separable) ∧
    ∀ (κ : ℂ) (y : Fin D → ℂ), coeff_le_lem_2 (coreArithmeticDef_2378 D u) = ∏ i, (X - C (y i)) →
      coeff_le_lem_2 (coreArithmeticDef_2378 D (u.tensorLiouvilleDef_6 κ)) = ∏ i, (X - C (κ ^ k * y i))

def IsAnalyticNormIffPred : Prop := ∀ k d n : ℕ, AnalyticOnNhd ℂ (fun w : ℂ × LinearRecurrenceNs90 k d n => w.2.tensorLiouvilleDef_6 w.1) univ ∧
  ∀ (u : LinearRecurrenceNs90 k d n) (κ : ℂ), u.tensorLiouvilleDef_6 1 = u ∧ (∀ κ', u.tensorLiouvilleDef_6 (κ' * κ) = (u.tensorLiouvilleDef_6 κ).tensorLiouvilleDef_6 κ') ∧
    (κ ≠ 0 → ((u.tensorLiouvilleDef_6 κ).PolynomialRingsNs74 ↔ u.PolynomialRingsNs74) ∧ ((u.tensorLiouvilleDef_6 κ).CoreArithmeticNs3170 ↔ u.CoreArithmeticNs3170) ∧ ((u.tensorLiouvilleDef_6 κ).General ↔ u.General)) ∧
    (‖κ‖ = 1 → ∀ v : ℂ → LinearRecurrenceNs90 k d n, LinearRecurrenceNs90.IsLinearRecurrenceEqPred132 (fun s => (v s).tensorLiouvilleDef_6 κ) → LinearRecurrenceNs90.IsLinearRecurrenceEqPred132 v)

def IsLinearRecurrenceEventuallyPred6 : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : Plane k d), 0 < k → ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ,
  (∃! v, IsTendstoEqPred6 S u z v) ∧ ∀ v, IsTendstoEqPred6 S u z v → ∀ᶠ b in 𝓝[>] z.1.re, ∀ᶠ w in 𝓝 (u, z), w.2 ∈ w.1.polynomial_rings_mem_of_has_deriv_deriv_lem univ →
    ∀ v', IsTendstoEqPred6 S w.1 w.2 v' → ∀ᶠ b' in 𝓝[>] w.2.1.re, ConvexMeasureNs1540 w.1 b' b w.2.1.im ∧ S.M w.1 b' b w.2.1.im v' = v

structure LinearRecurrenceNs108 (k d n : ℕ) extends ArtinGaloisNs206 k (d + 2) where
  R' : ArtinGaloisNs14 (d + n + 2)
  all : ConvexMeasureNs1206 k (d + 2) n → ConvexMeasureNs18 (d + n + 2)
  all_eq : ∀ u, (all u).1 = coreArithmeticDef_2378 _ u.1
  j : ConvexMeasureNs1206 k (d + 2) n → Fin (d + 2) ↪o Fin (d + n + 2)
  m : ConvexMeasureNs1206 k (d + 2) n → Fin n → Fin (d + n + 2)
  ε' : ConvexMeasureNs1206 k (d + 2) n → Fin (d + n + 2) → Sym2 (Fin k)
  branch : ∀ u i, R'.y (all u) (j u i) = R.y u.polynomial_rings_mem_of_has_deriv_deriv_lem.poly_deriv_ne_zero_lem i
  point : ∀ u i, R'.y (all u) (m u i) = (u.1.2 i).1 ∧ ∃ v, IsTendstoEqPred6 S u.1.1 (u.1.2 i) v ∧ ε' u (m u i) = s(v, v)
  cover : ∀ u p, p ∉ range (j u) ↔ p ∈ range (m u)
  extend : ∀ u, SchemesCurvesNs66 (j u) (ε u.polynomial_rings_mem_of_has_deriv_deriv_lem) (ε' u)

def IsLinearRecurrenceLePred24 : Prop := ∀ k d n : ℕ, 0 < k → k ≤ d + 2 → Nonempty (LinearRecurrenceNs108 k d n)

open Classical in
def IsContAbsLtPred : Prop := ∀ (k d n : ℕ) (Q : LinearRecurrenceNs108 k d n), Continuous Q.all ∧ ∀ u, IsCoreArithmeticExistsPred258 (Q.ε' u) ∧
  (∀ v, ¬Closed2 (Q.ε u.polynomial_rings_mem_of_has_deriv_deriv_lem) .univ v ∧ ¬Closed2 (Q.ε' u) .univ v) ∧ ∀ a b h v, ConvexMeasureNs1540 u.1.1 a b h → Q.S.M u.1.1 a b h v =
    combinatoricsGraphDef_16 (Q.ε' u) v (coreArithmeticDef_36 {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h})

def IsContEventuallyPred2 : Prop := ∀ (k d n : ℕ) (Q : LinearRecurrenceNs108 k d n),
  (∀ u, ∀ᶠ u' in 𝓝 u, CoreArithmeticNs3616 (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u')) ∧ ∀ (x : ℝ → ConvexMeasureNs1206 k (d + 2) n) φ,
    Continuous x → ComplexAnalyticNs154 Q.R'.K (Q.all ∘ x) φ → CoreArithmeticNs3616 φ (Q.ε' (x 0)) (Q.ε' (x (2 * Real.pi)))

def LinearRecurrenceNs108.CoreArithmeticClosureNs (Q : LinearRecurrenceNs108 k d n) (A : TowerConstants (ConvexMeasureNs1206 k (d + 2) n)) (Ω : Set (ConvexMeasureNs1206 k (d + 2) n)) (v : Fin k) : Prop :=
  IsClopen Ω ∧ ∀ (x : ℝ → ConvexMeasureNs1206 k (d + 2) n) φ g, Continuous x → x 0 ∈ Ω → ComplexAnalyticNs154 Q.R'.K (Q.all ∘ x) φ → IsContExistsPred A x g →
    (g = 1 ↔ ConvexMeasureFixedNs φ (Q.ε' (x 0))) ∧ ∀ w (l : ℤ), MatrixLinearNs2764 (Q.ε' (x 0)) .univ v w →
      φ w = (coreArithmeticDef_36 .univ ^ (k * l))⁻¹ * w * coreArithmeticDef_36 .univ ^ (k * l) → ∃ b, ∀ t, A.c t (g • b) = A.c t b - l

def IsLinearRecurrenceExistsPred44 : Prop := ∀ (k d n : ℕ) (Q : LinearRecurrenceNs108 k d n) u v, ∃ A Ω, u ∈ Ω ∧ Q.CoreArithmeticClosureNs A Ω v

def IsLinearRecurrenceExistsPred16 (u : LinearRecurrenceNs90 k d n) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ) : Prop := ConvexMeasureNs98 u.1 L a β ∧ ∀ i, ∃ t < L, (u.2 i).1 = β t

def IsLinearRecurrenceExistsPred24 : Prop := ∀ (k d n : ℕ) (u : LinearRecurrenceNs90 k d n), 0 < k → ∃ (η : ℝ) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ),
  IsLinearRecurrenceExistsPred16 (u.tensorLiouvilleDef_6 (exp (η * I))) L a β

def IsMonoLtPred (y : Fin d → ℂ) (L : ℕ) (a : ℕ → ℝ) (col : Fin d → ℕ) : Prop :=
  Monotone col ∧ ∀ i, col i < L ∧ (y i).re ∈ Ioo (a (col i)) (a (col i + 1))

def IsContAbsExistsPred2 : Prop := ∀ (d : ℕ) (R : ArtinGaloisNs14 d) (x : ℝ → ConvexMeasureNs18 d) L (a : ℕ → ℝ) col φ, StrictMono a → Continuous x →
  (∀ θ, ∃ col', IsMonoLtPred (R.y (x θ)) L a col') → IsMonoLtPred (R.y (x 0)) L a col → ComplexAnalyticNs154 R.K x φ → ∀ t,
    φ (coreArithmeticDef_36 {i | col i ≤ t}) = coreArithmeticDef_36 {i | col i ≤ t} ∧ φ (coreArithmeticDef_36 {i | col i = t}) = coreArithmeticDef_36 {i | col i = t}

def MatrixLinearExpansionNs (P : ∀ {k d n : ℕ}, LinearRecurrenceNs108 k d n → LinearRecurrenceNs90 k (d + 2) n → ℕ → (ℕ → ℝ) → (ℕ → ℂ) → ConvexMeasureNs1206 k (d + 2) n → Prop) :
    Prop := ∀ (k d n : ℕ) (Q : LinearRecurrenceNs108 k d n) u₀ L a β, IsLinearRecurrenceExistsPred16 u₀ L a β → ∃ O ∈ 𝓝 u₀, ∀ u, u.1 ∈ O → P Q u₀ L a β u

def IsAbsIffPred : Prop := MatrixLinearExpansionNs fun Q u₀ L a β u => (∃ col, IsMonoLtPred (Q.R'.y (Q.all u)) L a col) ∧
  ∀ col, IsMonoLtPred (Q.R'.y (Q.all u)) L a col → IsWittSubspaceEqPred530 Q.R u.polynomial_rings_mem_of_has_deriv_deriv_lem L a (col ∘ Q.j u) ∧
    (∀ i, β (col (Q.m u i)) = (u₀.2 i).1) ∧
    ∀ t < L, (u₀.1.IsWittSubspaceNeZeroPred14 (β t) ↔ ∀ v, Closed2 (Q.ε u.polynomial_rings_mem_of_has_deriv_deriv_lem) {i | col (Q.j u i) = t} v)

def IsAbsMemPred28 : Prop := MatrixLinearExpansionNs fun Q u₀ L a _ u => ∀ col t i i', IsMonoLtPred (Q.R'.y (Q.all u)) L a col → col (Q.m u i) = t →
  col (Q.m u i') = t → ∀ v ∈ Q.ε' u (Q.m u i), ∀ g ∈ core_arithmetic_prop_lem_12 {p | col p = t}, combinatoricsGraphDef_16 (Q.ε' u) v g ∈ Q.ε' u (Q.m u i') →
    u₀.2 i = u₀.2 i'

def IsSeparableEqPred8 : Prop := MatrixLinearExpansionNs fun Q u₀ _ _ _ u => ∀ i i', (u₀.1.F (u₀.2 i).1).Separable → u₀.2 i = u₀.2 i' →
  Q.ε' u (Q.m u i) = Q.ε' u (Q.m u i')

def IsLinearRecurrenceEqPred152 : Prop := MatrixLinearExpansionNs fun Q u₀ L a _ u => ∀ col, IsMonoLtPred (Q.R'.y (Q.all u)) L a col →
  (u₀.PolynomialRingsNs74 → ∀ p v, Closed2 (Q.ε' u) (core_arithmetic_prop_of_matrix_lem col p) v) ∧ (u₀.General → (∀ p v, Closed2 (Q.ε' u) (core_arithmetic_prop_of_matrix_lem col p) v) → u₀.PolynomialRingsNs74)

def IsContAbsEventuallyPred2 : Prop := ∀ (k d n : ℕ) (Q : LinearRecurrenceNs108 k d n) (u : ℂ → LinearRecurrenceNs90 k (d + 2) n) L a β v, ContinuousAt u 0 →
  IsLinearRecurrenceExistsPred16 (u 0) L a β → ¬LinearRecurrenceNs90.IsLinearRecurrenceEqPred132 u → ∀ᶠ s in 𝓝 (0 : ℂ), ∀ w col, w.1 = u s → IsMonoLtPred (Q.R'.y (Q.all w)) L a col →
    ∃ l t : ℕ, MatrixLinearNs2764 (Q.ε' w) .univ v (coreArithmeticDef_36 .univ ^ l * coreArithmeticDef_36 {p | col p ≤ t})

def IsLinearRecurrenceEqPred130 (P : ∀ {k d n : ℕ}, TowerConstants (ConvexMeasureNs1206 k d n) → Set (ConvexMeasureNs1206 k d n) → Prop) : Prop :=
  ∀ (k d n : ℕ) (Q : LinearRecurrenceNs108 k d n) A Ω v, Q.CoreArithmeticClosureNs A Ω v → P A Ω

def IsLinearRecurrenceExistsPred30 : Prop := IsLinearRecurrenceEqPred130 fun {k d n} A Ω => ∀ u₀ : LinearRecurrenceNs90 k d n, u₀.PolynomialRingsNs74 → ∃ O ∈ 𝓝 u₀,
  ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 ∈ O) → IsContExistsPred A x g → g = 1

def IsContAbsMemPred : Prop := IsLinearRecurrenceEqPred130 fun {k d n} A Ω => ∀ (H : ℝ × ℂ → LinearRecurrenceNs90 k d n) x x' g, Continuous H →
  (∀ w, (H w).PolynomialRingsNs74) → (∀ l, H (2 * Real.pi, l) = H (0, l)) →
  (∀ θ, {l | ¬(H (θ, l)).CoreArithmeticNs3170}.Finite ∧ (x θ).1 = H (θ, 0) ∧ (x' θ).1 = H (θ, 1)) → x 0 ∈ Ω → IsContExistsPred A x g →
    x' 0 ∈ Ω ∧ IsContExistsPred A x' g

def IsLinearRecurrenceEventuallyPred : Prop := IsLinearRecurrenceEqPred130 fun {k d n} A Ω => ∀ (u : ℂ → LinearRecurrenceNs90 k d n) (e : ℤ), AnalyticAt ℂ u 0 →
  ¬LinearRecurrenceNs90.IsLinearRecurrenceEqPred132 u → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω →
    (∀ θ, (x θ).1 = (u (circleMap 0 r θ)).tensorLiouvilleDef_6 (circleMap 0 r θ ^ e)) → IsContExistsPred A x g → ∃ b, ∀ t, A.c t (g • b) = A.c t b - e

def IsLinearRecurrenceEventuallyPred2 : Prop := IsLinearRecurrenceEqPred130 fun {k d n} A Ω => ∀ u : ℂ → LinearRecurrenceNs90 k d n, AnalyticAt ℂ u 0 → (u 0).General →
  ¬(u 0).PolynomialRingsNs74 → (∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).CoreArithmeticNs3170) → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω →
    (∀ θ, (x θ).1 = u (circleMap 0 r θ)) → IsContExistsPred A x g → g ≠ 1

def IsContIffPred : Prop := IsLinearRecurrenceEqPred130 fun {k d n} A Ω => ∀ (y : ℂ → ConvexMeasureNs1206 k d n) N e u,
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω) → LinearRecurrenceNs90.IsModel (fun s => (y s).1) N e u →
    A.CoreArithmeticNs206 y (A.IsCoreArithmeticExistsPred350 (-(e / N))) ∧ A.CoreArithmeticNs206 y fun g => g = 1 ↔ e = 0 ∧ (u 0).PolynomialRingsNs74

end Arithmetic2.MilnorWood.CoreArithmeticNs2162
