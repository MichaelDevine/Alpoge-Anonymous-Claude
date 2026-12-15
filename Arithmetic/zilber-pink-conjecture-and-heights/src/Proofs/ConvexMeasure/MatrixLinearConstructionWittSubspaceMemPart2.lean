module

public import Proofs.PolynomialRings.MatrixLinearConstructionValuesPolynomialRingsEqPart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearConstructionNs
open ConvexMeasureNs826 CoreArithmeticNs170

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {c : ℕ}
  {w : CoreArithmeticNs106 M j c} {s : B → ℕ} {C : ArtinGaloisNs4 w s} {r : ℝ} {Z : MatrixLinearNs598 C.𝕄 r} {a : ConvexMeasureStruct138 Z.N j}

namespace ConvexMeasureNs84
variable (ha : ConvexMeasureNs84 C Z a)
include ha

theorem witt_subspace_mem_of_submodule_lem {d : B → ℕ} {y : Z.N.toCoreArithmeticNs170.W} (hy : (fun _ : Unit => y) ∈ (a.G.core_arithmetic_prop_lem_12 {d}).1) (I) :
    (fun _ : Unit => Z.rep y I) ∈ (w.G.core_arithmetic_prop_lem_12 {h | absDef_156 I h = d}).1 := by
  rw [← (convex_measure_iff_lem_6 a.G).1 hy, MatrixLinearNs1280.supp_eq_lem_60, ha.convexMeasureDef_422, abs_eq_lem_1378]
  exact convex_measure_eq_zero_lem_906 w.G _ _

theorem abs_le_lem_1434 {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (d : B → ℕ) :
    a.G.core_arithmetic_prop_lem_12 {d} ≤ Z.lift (w.G.core_arithmetic_prop_lem_12 {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t}) := by
  intro y hy
  refine (Z.mem_lift _ y).2 fun I =>
    w.G.matrix_linear_eq_zero_lem_30 (fun h (hh : absDef_156 I h = d) _ => ?_) (ha.witt_subspace_mem_of_submodule_lem (y := y ()) hy I)
  subst hh
  exact fun β => ⟨(polynomial_rings_le_lem_550 I h β).1, (polynomial_rings_le_lem_550 I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩

theorem abs_exists_lem_216 {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (H : Set (B → ℕ)) : Z.lift (w.G.core_arithmetic_prop_lem_12 H) ≤
    a.G.core_arithmetic_prop_lem_12 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t} := by
  intro y hy
  refine convex_measure_mem_lem_484 a.G (v := y ()) fun d hd => Z.inj ?_
  rw [ha.convexMeasureDef_422, map_zero]
  funext I
  have hI := (convex_measure_iff_lem_6 w.G).1 ((Z.mem_lift _ y).1 hy I)
  have e : {h | absDef_156 I h = d} ∩ H = ∅ := Set.subset_empty_iff.1 fun h ⟨(hh : absDef_156 I h = d), hH⟩ =>
    hd ⟨h, hH, fun β => hh ▸ ⟨(polynomial_rings_le_lem_550 I h β).1,
      (polynomial_rings_le_lem_550 I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩⟩
  rw [abs_eq_lem_1378, ← hI, convex_measure_iff_lem_260, e, matrix_linear_eq_zero_lem_1066]
  rfl

theorem move (ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) (d : B → ℕ) : (a.G.core_arithmetic_prop_lem_12 {d}).matrixLinearDef_58 (coreArithmeticDef_584 a.T ε) ≤
    Z.lift ((w.G.core_arithmetic_prop_lem_12 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).matrixLinearDef_58 (w.U ε).1) := by
  rintro _ ⟨y, hy, rfl⟩
  refine (Z.mem_lift _ _).2 fun k => ⟨_, polynomial_rings_mem_lem_502 w.G
    (x := fun I => (w.U ε)⁻¹.1.1 (Z.rep ((coreArithmeticDef_584 a.T ε).1 (y ())) I)) (fun ξ => ?_) k,
    funext fun _ => LinearMap.congr_fun (congrArg Subtype.val (w.U ε).mul_inv) _⟩
  rw [polynomial_rings_eq_lem_7118, ha.val]
  refine convex_measure_mem_lem_112 w.G (f := ((w.U ε)⁻¹ * (w.U ξ)⁻¹ * w.U (ξ + ε)).1) (fun h hh h' hh' => ?_)
    (polynomial_rings_mem_lem_354 (fun I => w.G.matrix_linear_eq_zero_lem_30 (s' := {h | ∀ β, h β * p ^ j β ≤ d β})
      (fun h (hh : absDef_156 I h = d) _ β => hh ▸ (polynomial_rings_le_lem_550 I h β).1)
      (ha.witt_subspace_mem_of_submodule_lem (y := y ()) hy I)) _)
  obtain ⟨β, hβ⟩ := not_forall.1 hh'
  refine w.IsAbsPropPred42 ξ ε h h' β (Nat.lt_of_mul_lt_mul_right (?_ : (h β + c) * p ^ j β < _))
  have := hh β
  rw [add_mul]; omega
end ConvexMeasureNs84

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearConstructionNs
