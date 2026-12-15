import Proofs.LinearRecurrence.MilnorWoodCoreArithmeticNs30
import Proofs.ConvexMeasure.WittSubspaceNs138AbelianHeightsNs166
import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140
open Order CoreArithmeticNs52 Complex

def CoreArithmeticNs72 {P B G : Type} [TopologicalSpace P] [Group G] (K : B → B → G) (x : P → B) (f : P → G) : Prop :=
  ∀ p, ∀ᶠ p' in 𝓝 p, f p' = K (x p) (x p') * f p

def ComplexAnalyticNs154 {B G : Type} [Group G] (K : B → B → G) (x : ℝ → B) (g : G) : Prop :=
  ∃ f, CoreArithmeticNs72 K x f ∧ f 0 = 1 ∧ f (2 * Real.pi) = g

def ContStruct8 : Prop := ∀ (B G : Type) [TopologicalSpace B] [Group G] (K : B → B → G), IsCoreArithmeticNeZeroPred26 K →
  (∀ x : ℝ → B, Continuous x → (∃! g, ComplexAnalyticNs154 K x g) ∧ ∀ g, Function.Periodic x (2 * Real.pi) → ComplexAnalyticNs154 K x g →
    ∀ n : ℤ, ComplexAnalyticNs154 K (fun θ => x (n * θ)) (g ^ n)) ∧ ∀ (x : ℝ × ℝ → B) g g', Continuous x →
  Function.Periodic x (2 * Real.pi, 0) → Function.Periodic x (0, 2 * Real.pi) → ComplexAnalyticNs154 K (fun θ => x (θ, 0)) g →
    ComplexAnalyticNs154 K (fun θ => x (0, θ)) g' → Commute g g' ∧ ComplexAnalyticNs154 K (fun θ => x (θ, θ)) (g' * g)

abbrev ConvexMeasureNs18 (d : ℕ) : Type := {b : Fin d → ℂ // (coeff_le_lem_2 b).Separable}

structure ArtinGaloisNs14 (d : ℕ) where
  y : ConvexMeasureNs18 d → Fin d → ℂ
  π : ConvexMeasureNs18 d → ConvexMeasureNs18 d → Perm (Fin d)
  K : ConvexMeasureNs18 d → ConvexMeasureNs18 d → MulAut (Order.CoreArithmeticNs212 d)
  prod : ∀ b, coeff_le_lem_2 b.1 = ∏ i, (X - C (y b i))
  sorted : ∀ b, StrictMono fun i => toLex ((y b i).re, (y b i).im)
  sum_ne_zero_of_abs_lem : ∀ b p, Tendsto (fun b' => y b' (π b b' p)) (𝓝 b) (𝓝 (y b p))
  cocycle : IsCoreArithmeticNeZeroPred26 K
  lift : ∀ b b', ConvexMeasureNs256 (π b b') (K b b')
  low : ∀ b b' (P : Finset (Fin d)), (∀ p ∈ P, ∀ q ∉ P, q < p → π b b' q < π b b' p) →
    K b b' (coreArithmeticDef_36 P) = coreArithmeticDef_36 (P.map (π b b').toEmbedding)

def SchemesCurvesNs854 : Prop := ∀ d : ℕ, ∃ lift : Perm (Fin d) → MulAut (Order.CoreArithmeticNs212 d), (∀ π, ConvexMeasureNs256 π (lift π)) ∧
  (∀ π π', IsCoreArithmeticLtPred52 π π' → lift (π' * π) = lift π' * lift π) ∧ ∀ (π : Perm (Fin d)) (P : Finset (Fin d)),
    (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) → lift π (coreArithmeticDef_36 P) = coreArithmeticDef_36 (P.map π.toEmbedding)

def IsAnalyticNatDegNormEventuallyPred : Prop := ∀ (d : ℕ) (b : Fin d → ℂ), (coeff_le_lem_2 b).Monic ∧ (coeff_le_lem_2 b).natDegree = d ∧
  (∃ v : (Fin d → ℂ) → Fin d → ℂ, AnalyticOnNhd ℂ v univ ∧ ∀ y, coeff_le_lem_2 (v y) = ∏ i, (X - C (y i))) ∧
  (∀ b', coeff_le_lem_2 b' = coeff_le_lem_2 b → b' = b) ∧ ∀ y : Fin d → ℂ, coeff_le_lem_2 b = ∏ i, (X - C (y i)) → ∀ δ > (0 : ℝ),
    ∀ᶠ b' in 𝓝 b, ∃ y' : Fin d → ℂ, coeff_le_lem_2 b' = ∏ i, (X - C (y' i)) ∧ ‖y' - y‖ < δ

def IsLinearRecurrenceEqPred148 : Prop := ∀ d : ℕ, Nonempty (ArtinGaloisNs14 d)

def WittSubspaceNs788 : Prop := ∀ (d : ℕ) (R : ArtinGaloisNs14 d) (x : ℝ → ConvexMeasureNs18 d) (a : ℝ) g, Continuous x →
  (∀ θ i, (R.y (x θ) i).re ≠ a) → ComplexAnalyticNs154 R.K x g → g (coreArithmeticDef_36 .univ) = coreArithmeticDef_36 .univ ∧
    g (coreArithmeticDef_36 {i | (R.y (x 0) i).re < a}) = coreArithmeticDef_36 {i | (R.y (x 0) i).re < a}

def IsContMonoNormLtPred : Prop := ∀ (d : ℕ) (R : ArtinGaloisNs14 d) (x : ℝ → ConvexMeasureNs18 d) (col : Fin d → ℕ) (c : Fin d → ℂ) (m : ℕ) g,
  Continuous x → Monotone col → (∀ i j, col i = col j → c i = c j) → (∀ i j, col i < col j →
    (c i).re + ‖R.y (x 0) i - c i‖ < (c j).re - ‖R.y (x 0) j - c j‖) →
  (∀ θ : ℝ, coeff_le_lem_2 (x θ).1 = ∏ i, (X - C (c i + exp (m * θ * I) * (R.y (x 0) i - c i)))) → ComplexAnalyticNs154 R.K x g → IsCombinatoricsGraphEqPred20 col m g

def IsSeparableProdEventuallyPred : Prop := ∀ (d : ℕ) (b : ℂ → Fin d → ℂ), AnalyticAt ℂ b 0 → (∀ᶠ s in 𝓝[≠] (0 : ℂ), (coeff_le_lem_2 (b s)).Separable) →
  ∃ (N : ℕ) (y : ℂ → Fin d → ℂ), 0 < N ∧ AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), coeff_le_lem_2 (b (s ^ N)) = ∏ i, (X - C (y s i))

def IsInjMonoProdEventuallyPred : Prop := ∀ (d : ℕ) (R : ArtinGaloisNs14 d) (y : ℂ → Fin d → ℂ), AnalyticAt ℂ y 0 →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s)) → (∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j) →
  ∃ ω : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (m : ℕ) (x : ℝ → ConvexMeasureNs18 d) g,
    (∀ θ, coeff_le_lem_2 (x θ).1 = ∏ i, (X - C (y (circleMap 0 r (ω + m * θ)) i))) → ComplexAnalyticNs154 R.K x g →
      ∃ (col : Fin d → ℕ) (φ : MulAut (Order.CoreArithmeticNs212 d)) (l : List (MulAut (Order.CoreArithmeticNs212 d))), g = l.prod * φ ∧ Monotone col ∧
        IsCombinatoricsGraphEqPred20 col m φ ∧ (∀ ψ ∈ l, ∃ col', Monotone col' ∧ IsCombinatoricsGraphEqPred20 col' m ψ) ∧ ∀ p q i j,
          R.y (x 0) p = y (circleMap 0 r ω) i → R.y (x 0) q = y (circleMap 0 r ω) j → (col p = col q ↔ y 0 i = y 0 j)

variable {k d : ℕ}

def MatrixLinearNs2330 (u : Plane k d) (a h : ℝ) : Prop := (u.F ⟨a, h⟩).Separable

def ConvexMeasureNs1540 (u : Plane k d) (a b h : ℝ) : Prop := a ≤ b ∧ (∀ t, MatrixLinearNs2330 u a t ∧ MatrixLinearNs2330 u b t) ∧ ∀ x ∈ Icc a b, MatrixLinearNs2330 u x h

def CoreArithmeticStruct388 : Prop := ∀ k d : ℕ, 0 < k →
  IsCoveringMapOn (fun z : {z : (Plane k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1)
    {w | (w.1.F w.2).Separable} ∧ IsOpen {w : Plane k d × ℂ | (w.1.F w.2).Separable} ∧ ∀ u : Plane k d,
  (∀ T, (u.F T).Monic ∧ (u.F T).natDegree = k) ∧ {T | ¬(u.F T).Separable}.Finite ∧
  (∃ ρ : ℝ, ∀ᶠ u' in 𝓝 u, ∀ T, ρ < ‖T‖ → (u'.F T).Separable) ∧ (∀ β, (u.F β).Separable → u.IsCardEventuallyPred2 β k) ∧
  ∀ (O : Set ℂ) (Y : ℂ → ℂ), IsOpen O → ContinuousOn Y O → (∀ T ∈ O, (T, Y T) ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem O) → DifferentiableOn ℂ Y O

def IsContSeparableNormExistsPred : Prop := ∀ k d : ℕ, 0 < k → ∃ (ρ : Plane k d → ℝ) (W : Plane k d × ℂ → ℂ), Continuous ρ ∧
  ContinuousOn W {w | ρ w.1 < ‖w.2‖} ∧ ∀ u t, ρ u < ‖t‖ → t ≠ 0 ∧ (u.F (t ^ k)).Separable ∧
    BijOn (fun t' => W (u, t')) {t' | t' ^ k = t ^ k} ((u.F (t ^ k)).rootSet ℂ)

structure Frame (k d : ℕ) where
  Y : Fin k → Plane k d × ℝ × ℝ → ℂ
  M : Plane k d → ℝ → ℝ → ℝ → Perm (Fin k)
  line : ∀ u a h, (∀ t, MatrixLinearNs2330 u a t) → BijOn (fun j => Y j (u, a, h)) univ ((u.F ⟨a, h⟩).rootSet ℂ) ∧
    (∀ j, ContinuousAt (Y j) (u, a, h)) ∧ ∀ᶠ w in 𝓝 (u, a), ∀ t, MatrixLinearNs2330 w.1 w.2 t
  cross : ∀ u a b h j, ConvexMeasureNs1540 u a b h → ∃ η : ℝ → ℂ, ContinuousOn η (Icc a b) ∧
    (∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x)) ∧ η a = Y j (u, a, h) ∧ η b = Y (M u a b h j) (u, b, h)
  low : ∀ u, ∀ᶠ h in atBot, ∀ a b, ConvexMeasureNs1540 u a b h → M u a b h = 1
  top : ∀ u, ∀ᶠ a in atTop, ConvexMeasureNs1540 u (-a) a a ∧ ∀ j j', (M u (-a) a a).SameCycle j j'

def IsLinearRecurrenceLtPred6 : Prop := ∀ k d : ℕ, 0 < k → Nonempty (Frame k d)

def IsLinearRecurrenceEventuallyPred4 : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : Plane k d) (a b h : ℝ), 0 < k → ConvexMeasureNs1540 u a b h →
  (∀ c, ConvexMeasureNs1540 u b c h → S.M u a c h = S.M u b c h * S.M u a b h) ∧
  (∀ h', h ≤ h' → (∀ x ∈ Icc a b, ∀ t ∈ Icc h h', MatrixLinearNs2330 u x t) → S.M u a b h' = S.M u a b h) ∧
  ∀ᶠ u' in 𝓝 u, ConvexMeasureNs1540 u' a b h ∧ S.M u' a b h = S.M u a b h

def IsCardEventuallyPred : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : Plane k d) (a b h h' : ℝ) (β : ℂ), 0 < k → β.re ∈ Ioo a b →
  β.im ∈ Ioo h h' → (∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → MatrixLinearNs2330 u x t) →
  u.IsCardEventuallyPred2 β (Nat.card (Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w)) ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ x t j j', (⟨x, t⟩ : ℂ) ∈ ball β r → x ≠ β.re →
      (if x < β.re then (S.M u a b h)⁻¹ * S.M u a b h' else S.M u a b h' * (S.M u a b h)⁻¹).SameCycle j j' →
        (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t))

def IsAbsEventuallyPred2 : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : Plane k d) (a b : ℝ) (l : Fin k → ℂ), 0 < k →
  (∀ a' b' h j, a < a' → b' < b → ConvexMeasureNs1540 u a' b' h → l (S.M u a' b' h j) = l j) → ∃ e : ℂ × ℂ → ℂ,
    (∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem {T | T.re ∈ Ioo a b}, e z ∈ range l ∧ ∀ᶠ z' in 𝓝[u.polynomial_rings_mem_of_has_deriv_deriv_lem univ] z, e z' = e z) ∧
    ∀ x ∈ Ioo a b, (∀ t, MatrixLinearNs2330 u x t) → ∀ t j, e (⟨x, t⟩, S.Y j (u, x, t)) = l j

def PolynomialRingsStruct76 : Prop := ∀ k d : ℕ, AnalyticOnNhd ℂ (fun w : ℂ × Plane k d => Plane.tensorLiouvilleDef_6 w.1 w.2) univ ∧
  ∀ (u : Plane k d) (κ : ℂ), Plane.tensorLiouvilleDef_6 1 u = u ∧ (∀ κ', Plane.tensorLiouvilleDef_6 (κ' * κ) u = Plane.tensorLiouvilleDef_6 κ' (Plane.tensorLiouvilleDef_6 κ u)) ∧
    (∀ y : Fin d → ℂ, coeff_le_lem_2 u.2 = ∏ i, (X - C (y i)) → coeff_le_lem_2 (Plane.tensorLiouvilleDef_6 κ u).2 = ∏ i, (X - C (κ ^ k * y i))) ∧
    (κ ≠ 0 → (∀ T, ((Plane.tensorLiouvilleDef_6 κ u).F (κ ^ k * T)).Separable ↔ (u.F T).Separable) ∧
      ((Plane.tensorLiouvilleDef_6 κ u).PolynomialRingsNs74 ↔ u.PolynomialRingsNs74) ∧ ((Plane.tensorLiouvilleDef_6 κ u).CoreArithmeticNs3170 ↔ u.CoreArithmeticNs3170)) ∧
    (‖κ‖ = 1 → ∀ v : ℂ → Plane k d, Plane.IsLinearRecurrenceEqPred132 (fun s => Plane.tensorLiouvilleDef_6 κ (v s)) → Plane.IsLinearRecurrenceEqPred132 v)

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
