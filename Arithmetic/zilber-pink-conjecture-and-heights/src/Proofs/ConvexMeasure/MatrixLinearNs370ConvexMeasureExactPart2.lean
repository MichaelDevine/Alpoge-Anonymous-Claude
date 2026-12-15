module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart42

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

def ConvexMeasureExactNs {L : Type*} [CoreArithmeticExtendNs4 L] (z : FilteredRingGrading L) (R : ℝ) : Prop :=
  z.step (-R) = ⊤ ∧ ∀ a > R, z.step a = ⊥

def IsConvexMeasureEqPred84 {L : Type*} [CoreArithmeticExtendNs4 L] (z : FilteredRingGrading L) (δ R : ℝ) : Prop :=
  (∀ a, z.step a = z.step (δ * ⌈a / δ⌉)) ∧ ConvexMeasureExactNs z R

variable {K : Type} [Field K] [Infinite K]

structure ConvexMeasureNs832 (M : ConvexMeasureNs826.{0} K) (hM : M.mass_2 = 1) where
  S : Type
  [rk : CoreArithmeticExtendNs4 S]
  prop_fld_610 : mass_2 S = 1
  ev : K → S →o M.Sub Unit
  core_arithmetic_eq_lem_11058 : ∀ s x, val (ev s x) = val x
  scheme_eq_lem_162 : ∀ s, ev s ⊤ = ⊤
  IsAbelianHeightsLePred24 : BoundedLatticeHom (M.Sub Unit) S
  prop_fld_1636 : ∀ s U, ev s (IsAbelianHeightsLePred24 U) = U
  dg : S → ℝ≥0∞
  convex_measure_eq_zero_lem_658 : ∀ U, dg (IsAbelianHeightsLePred24 U) = 0
  core_arithmetic_le_of_tendsto_lem_14 : ∀ (x : ℕ → S) (y : S) (c : ℝ≥0∞),
    Tendsto (fun i => ConvexMeasureNs2062.convexMeasureDef_34 (x i) y) atTop (𝓝 0) →
    (∀ i, dg (x i) ≤ c) → dg y ≤ c
  drop : ∀ (x y : S) (T : Finset K),
    dg (x ⊔ y) + dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (ev s x ⊓ ev s y) - val (x ⊓ y)) ≤
      dg x + dg y
  push : ∀ φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170,
    (∀ (ι : Type) [Fintype ι] (A : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := M) (φ.app ι A) = ConvexMeasureNs826.matrixLinearDef_900 A) →
    ∃ ψ : BoundedLatticeHom S S, (∀ x, val (ψ x) = val x) ∧
      (∀ s x, ev s (ψ x) = φ.app Unit (ev s x)) ∧
      ∀ x, dg (ψ x) ≤ dg x
  hn : ∀ {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k), ∃ h : FilteredRingGrading S,
    (∀ s a, ev s (h.step a) = ((D.h hM).convex_measure_eq_lem_120 (s, 1)).step a) ∧
    ∫⁻ a, dg (h.step a) ≤ ENNReal.ofReal (D.h hM).matrix_linear_le_lem_12 ∧
    ∀ (U : Fin k → M.Sub Unit) (c : Fin k → K), (∀ v, D.z v = FilteredRingGrading.propIndicator (U v)) →
      (∀ v, D.g v = ConvexMeasureNs2026.matrixDef_26 (c v : OnePoint K)) → ∀ x, dg x ≠ ∞ →
      ∑ v, val (U v ⊓ ev (c v) x) - (dg x).toReal ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator x) h
attribute [instance] ConvexMeasureNs832.rk

namespace ConvexMeasureNs832
variable {M : ConvexMeasureNs826.{0} K} {hM : M.mass_2 = 1} (L : ConvexMeasureNs832 M hM)
def artin_galois_eventually_lem_124 (s : K) (ξ : FilteredRingGrading L.S) : M.F := FilteredRingGrading.convex_measure_prop_lem_10 (L.ev s) (L.core_arithmetic_eq_lem_11058 s) (L.scheme_eq_lem_162 s) ξ
def integralDef_50 (ξ : FilteredRingGrading L.S) : ℝ≥0∞ := ∫⁻ a, L.dg (ξ.step a)
theorem convex_measure_eq_lem_332 (U : M.Sub Unit) : val (L.IsAbelianHeightsLePred24 U) = val U := by
  rw [← L.core_arithmetic_eq_lem_11058 0, L.prop_fld_1636]
def convexMeasureDef_278 (x : M.F) : FilteredRingGrading L.S :=
  FilteredRingGrading.convex_measure_prop_lem_10 (⟨L.IsAbelianHeightsLePred24, OrderHomClass.mono L.IsAbelianHeightsLePred24⟩ : M.Sub Unit →o L.S) L.convex_measure_eq_lem_332 L.IsAbelianHeightsLePred24.map_top' x
variable {ι : Type} [Fintype ι]
def InjTypeclass (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : FilteredRingGrading L.S) : ℝ :=
  (𝔼 i, dist (z i) (L.artin_galois_eventually_lem_124 (ν i) ξ) ^ 2) / 2 + ϑ * (L.integralDef_50 ξ).toReal
def convexMeasureDef_340 (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : FilteredRingGrading L.S) : ℝ :=
  (𝔼 i, tensorLiouvilleDef_126 (z i) (L.artin_galois_eventually_lem_124 (ν i) ξ)) - ϑ * (L.integralDef_50 ξ).toReal
def ConvexMeasureNs24 (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : FilteredRingGrading L.S) : Prop :=
  L.integralDef_50 ξ ≠ ∞ ∧ ∀ ζ, L.integralDef_50 ζ ≠ ∞ → L.InjTypeclass ν ϑ z ξ + dist ζ ξ ^ 2 / 2 ≤ L.InjTypeclass ν ϑ z ζ
end ConvexMeasureNs832

open Classical in
def CoreArithmeticNs48 {ι K : Type} [Fintype ι] (ν : ι → K) (π : ℝ) : Prop :=
  ∀ c, ((Finset.univ.filter fun i => ν i = c).card : ℝ) ≤ π * Fintype.card ι

end PlacedTensorLiouville.MatrixLinearNs370
