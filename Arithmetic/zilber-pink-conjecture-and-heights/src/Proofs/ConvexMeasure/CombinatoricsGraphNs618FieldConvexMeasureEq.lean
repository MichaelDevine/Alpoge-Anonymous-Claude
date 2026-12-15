module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.ConvexMeasure.LiftConeConvexMeasure714Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart18
import Proofs.ConvexMeasure.MatrixLinearNs1134ConvexMeasure14

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

section Field
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} (c : Core W)

theorem convex_measure_eq_lem_1972 (u : ℕ → c.W'.M.F) (N : ℕ) :
    c.convexMeasureDef_4 (MatrixLinearNs370.abs_eq_zero_lem_246 u N) = MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => c.convexMeasureDef_4 (u i)) N := by
  induction N with
  | zero => exact c.convex_measure_eq_zero_lem_332
  | succ n ih =>
    show c.convexMeasureDef_4 (MatrixLinearNs370.abs_eq_zero_lem_246 u n ⊞₂ u n) = MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => c.convexMeasureDef_4 (u i)) n ⊞₂ c.convexMeasureDef_4 (u n)
    rw [c.convex_measure_eq_lem_510, ih]

theorem convex_measure_eq_lem_590 {σ : Type} (l : List σ) (u : σ → c.W'.M.F) :
    c.convexMeasureDef_4 ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => c.convexMeasureDef_4 (u i)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact c.convex_measure_eq_zero_lem_332
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [c.convex_measure_eq_lem_510, ih]

theorem convex_measure_eq_lem_4824 (u : ℕ → c.W'.M.F) (N : ℕ) : c.convexMeasureDef_4 (MatrixLinearNs370.convexMeasureDef_132 u N) = convexMeasureDef_132 (fun i => c.convexMeasureDef_4 (u i)) N := by
  unfold MatrixLinearNs370.convexMeasureDef_132
  rw [c.convex_measure_eq_zero_lem_566, convex_measure_eq_lem_1972]

theorem convex_measure_eq_lem_4208 {σ : Type} (s : Finset σ) (u : σ → c.W'.M.F) : c.convexMeasureDef_4 (core_arithmetic_prop_lem_1546 s u) = core_arithmetic_prop_lem_1546 s fun i => c.convexMeasureDef_4 (u i) := convex_measure_eq_lem_590 c s.toList u

theorem convex_measure_eq_lem_4374 {S : Subgroup convexMeasureDef_312} {N : ℕ} (θ : Fin N → S) (u : c.W'.M.F) (i : ℕ) :
    c.convexMeasureDef_4 (Lift.IsConvexMeasureLePred50 θ u i) = Lift.IsConvexMeasureLePred50 θ (c.convexMeasureDef_4 u) i := by
  unfold Lift.IsConvexMeasureLePred50
  by_cases h : i < N <;> simp [h, c.convex_measure_eq_lem_3386]

theorem convex_measure_eq_lem_5550 (S : Subgroup convexMeasureDef_312) [Finite S] (u : c.W'.M.F) : c.convexMeasureDef_4 (Lift.IsAbsMemPred4 S u) = Lift.IsAbsMemPred4 S (c.convexMeasureDef_4 u) := by
  haveI : Fintype S := Fintype.ofFinite S
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * norm_integral_eq_of_measurable_lem u ^ 2 / ε ^ 2)
  have val_fld_4070 : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  have h1 := Lift.convex_measure_le_lem_3490 S (u := u) (R := norm_integral_eq_of_measurable_lem u) le_rfl val_fld_4070
  have h2 := Lift.convex_measure_le_lem_3490 S (u := c.convexMeasureDef_4 u) (R := norm_integral_eq_of_measurable_lem u) (le_of_eq (c.convex_measure_eq_lem_6734 u u).2) val_fld_4070
  have h3 := add_le_add h1 h2
  rw [← Finset.expect_add_distrib] at h3
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h3
  have hm : c.convexMeasureDef_4 (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ u) N) = MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ (c.convexMeasureDef_4 u)) N := by
    rw [convex_measure_eq_lem_4824]
    congr 1
    funext i
    exact convex_measure_eq_lem_4374 c θ u i
  have hd : dist (c.convexMeasureDef_4 (Lift.IsAbsMemPred4 S u)) (Lift.IsAbsMemPred4 S (c.convexMeasureDef_4 u)) ≤
      dist (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ u) N) (Lift.IsAbsMemPred4 S u) +
        dist (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ (c.convexMeasureDef_4 u)) N) (Lift.IsAbsMemPred4 S (c.convexMeasureDef_4 u)) := by
    calc _ ≤ dist (c.convexMeasureDef_4 (Lift.IsAbsMemPred4 S u)) (c.convexMeasureDef_4 (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ u) N)) +
          dist (c.convexMeasureDef_4 (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ u) N)) (Lift.IsAbsMemPred4 S (c.convexMeasureDef_4 u)) := dist_triangle _ _ _
      _ = _ := by rw [c.convex_measure_eq_lem_1636.dist_eq, dist_comm, hm]
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast val_fld_4070
  have hb : 4 * norm_integral_eq_of_measurable_lem u ^ 2 / N < ε ^ 2 := by
    rw [div_lt_iff₀ h_le_hyp_1950]
    rw [div_lt_iff₀ (by positivity)] at hN
    linarith
  have e : 4 * norm_integral_eq_of_measurable_lem u ^ 2 / N = 2 * (norm_integral_eq_of_measurable_lem u ^ 2 / N + norm_integral_eq_of_measurable_lem u ^ 2 / N) := by ring
  set a := dist (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ u) N) (Lift.IsAbsMemPred4 S u)
  set b := dist (MatrixLinearNs370.convexMeasureDef_132 (Lift.IsConvexMeasureLePred50 θ (c.convexMeasureDef_4 u)) N) (Lift.IsAbsMemPred4 S (c.convexMeasureDef_4 u))
  have ha : 0 ≤ a := dist_nonneg
  have hb' : 0 ≤ b := dist_nonneg
  have hab : a ^ 2 + b ^ 2 ≤ norm_integral_eq_of_measurable_lem u ^ 2 / N + norm_integral_eq_of_measurable_lem u ^ 2 / N := hθ
  have hsq : (a + b) ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hle : a + b ≤ ε := by nlinarith
  linarith

theorem convex_measure_eq_lem_6622 {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) (u : c.W'.M.F) : c.convexMeasureDef_4 (absDef_484 Z u) = absDef_484 Z (c.convexMeasureDef_4 u) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨I, h1, h2⟩ :=
    ((Lift.convex_measure_eventually_lem_156 IsConvexMeasureExistsPred82 u (half_pos hε)).and (Lift.convex_measure_eventually_lem_156 IsConvexMeasureExistsPred82 (c.convexMeasureDef_4 u) (half_pos hε))).exists
  haveI := Lift.convex_measure_eq_lem_994 Z I
  calc dist (c.convexMeasureDef_4 (absDef_484 Z u)) (absDef_484 Z (c.convexMeasureDef_4 u))
      ≤ dist (c.convexMeasureDef_4 (absDef_484 Z u)) (c.convexMeasureDef_4 (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) u)) +
          dist (c.convexMeasureDef_4 (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) u)) (absDef_484 Z (c.convexMeasureDef_4 u)) := dist_triangle _ _ _
    _ = dist (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) u) (absDef_484 Z u) +
          dist (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 Z I) (c.convexMeasureDef_4 u)) (absDef_484 Z (c.convexMeasureDef_4 u)) := by
        rw [c.convex_measure_eq_lem_1636.dist_eq, dist_comm, convex_measure_eq_lem_5550]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := by ring

theorem convex_measure_eq_lem_2288 (u : c.W'.M.F) : c.convexMeasureDef_4 (absDef_564 u) = absDef_564 (c.convexMeasureDef_4 u) := by
  have IsConvexMeasureExistsPred82 : Loc (fun _ : towerBound => ()) := ⟨∅, fun _ _ _ => rfl⟩
  rw [← convex_measure_iff_lem_194 () u, ← convex_measure_iff_lem_194 () (c.convexMeasureDef_4 u)]
  exact convex_measure_eq_lem_6622 c IsConvexMeasureExistsPred82 u

theorem abs_mem_lem_372 (I : Finset CombinatoricsGraphNs16) : c.convexMeasureDef_4 (convexMeasureDef_424 c.W' I) = convexMeasureDef_424 W I := by
  show ConvexMeasureNs826.matrix_linear_prop_lem_2170 c.φ (c.matrixLinearDef_900 Unit) (c.W'.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ I)) = W.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ I)
  exact c.F _ (convex_measure_eq_lem_3806 I)

end Field

section Char
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} (c : Core W)

theorem convex_measure_eq_of_inj_zmod_lem_4 {k : ℕ} (e : Fin k → ℤ) (he : Function.Injective fun i => (e i : AlgebraicClosure (ZMod p)))
    (z : Fin k → c.W'.M.F) (s : ℤ) : c.convexMeasureDef_4 (IsConvexMeasureExistsPred82 p e z s) = IsConvexMeasureExistsPred82 p e (fun v => c.convexMeasureDef_4 (z v)) s := (convex_measure_prop_lem_618 p he c.φ (c.matrixLinearDef_900 Unit) z s).symm

end Char

end AnalyticZeroFree
