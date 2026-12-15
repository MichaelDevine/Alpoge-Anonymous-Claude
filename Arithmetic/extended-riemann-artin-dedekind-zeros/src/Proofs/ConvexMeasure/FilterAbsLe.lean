module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
import Proofs.CoreArithmetic.AnalyticZeroFreeArithArtinGaloisEq
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

def IsAbsLePred {m : ℕ} : Node2 → (Fin (m + 1) → ℤ) → Fin (m + 1) → ℤ
  | none, Z => Z ∘ Fin.rev
  | some v, Z => sumDef_528 v Z

def IsConvexMeasureLePred98 {Φ : Type} {m : ℕ} (v : Node2) (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) :
    Φ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ℤ :=
  fun p => IsAbsLePred v (fun l => x (p.1, l)) p.2

section MatrixLinearTransportNs

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def convexMeasureDef_194 (v : Node2) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : towerBound → Γ) : w.A.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.range m) fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (T (X o))

theorem convex_measure_eq_lem_7350 (v : Node2) (T : Γ → Φ × Fin (m + 1) → ℤ) : Eqv (convexMeasureDef_194 (w := w) v T) := by
  intro g X hX
  simp only [convexMeasureDef_194]
  rw [abs_eq_lem_178]
  exact convex_measure_eq_lem_5068 fun i _ => convex_measure_eq_lem_5350 g (hX.1.comp fun x => IsConvexMeasureLePred98 v i (T x))

theorem convex_measure_prop_lem_1086 (v : Node2) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    (convexMeasureDef_194 (w := w) v T X).integrable_integral_eq_of_tendsto_lem = 0 := by
  simp only [convexMeasureDef_194]
  rw [AnalyticZeroFree.artin_galois_eq_zero_lem_582]
  exact Finset.sum_eq_zero fun i _ =>
    (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 (hX.1.comp fun x => IsConvexMeasureLePred98 v i (T x)))).1

theorem convex_measure_prop_lem_974 {Δ τ : Type} {Z : towerBound → Δ} (s : Finset τ) {u : τ → w.A.M.F}
    (hu : ∀ i ∈ s, ConvexMeasureConeNs2 Z (u i)) : ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 s u) := by
  intro g hg
  rw [abs_eq_lem_178]
  exact convex_measure_eq_lem_5068 fun i hi => hu i hi g hg

theorem convex_measure_prop_lem_160 (v : Node2) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    ConvexMeasureConeNs2 X (convexMeasureDef_194 (w := w) v T X) := by
  simp only [convexMeasureDef_194]
  exact convex_measure_prop_lem_974 _ fun i _ => (convex_measure_eq_lem_6708 (hX.1.comp fun x => IsConvexMeasureLePred98 v i (T x))).mono
    fun ω ω' h => congrArg (fun x => IsConvexMeasureLePred98 v i (T x)) h

def convexMeasureDef_10 (m : ℕ) (v : Node2) (T : Γ → Φ × Fin (m + 1) → ℤ) : ConvexMeasureNs1988 w Γ where
  Y := convexMeasureDef_194 v T
  eqv := convex_measure_eq_lem_7350 v T
  mean := convex_measure_prop_lem_1086 v T
  fix := convex_measure_prop_lem_160 v T

end MatrixLinearTransportNs

section h_step_hyp_41644

variable {Γ : Type} [Fintype Γ]

def injAbsDef_2 : Fin 3 → Node2 := ![none, some (-2), some (-1)]

def mvpolyPolyDef_574 : Node2 → ℝ≥0
  | none => 4
  | some _ => 3

theorem inj_eq_lem_582 : Function.Injective (![0, 1, 2] : Fin 3 → ℤ) := by
  unfold Function.Injective
  decide

def convexMeasureDef_876 (ϖ : ℝ≥0) (R : ℕ) (z : Node2 → ConvexMeasureNs1988 w Γ) : ConvexMeasureNs1988 w Γ :=
  ConvexMeasureNs1988.smul 3 (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (z (injAbsDef_2 i)))

end h_step_hyp_41644

end ArtinDedekindLSeries.Filter
