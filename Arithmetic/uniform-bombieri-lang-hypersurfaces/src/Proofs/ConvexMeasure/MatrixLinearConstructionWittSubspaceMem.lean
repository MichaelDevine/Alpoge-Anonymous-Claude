module

public import Proofs.PolynomialRings.MatrixLinearConstructionValuesPolynomialRingsEq

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearConstructionNs
open ConvexMeasureNs826 CoreArithmeticNs170

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {c : ℕ}
  {w : CoreArithmeticNs106 M j c} {s : B → ℕ} {C : ArtinGaloisNs4 w s} {r : ℝ} {Z : MatrixLinearNs598 C.𝕄 r} {a : ConvexMeasureStruct138 Z.N j}

namespace ConvexMeasureNs84
variable (ha : ConvexMeasureNs84 C Z a)
include ha

theorem witt_subspace_mem_of_submodule_lem {d : B → ℕ} {y : Z.N.toCoreArithmeticNs170.W} (hy : (fun _ : Unit => y) ∈ (a.G.core_arithmetic_prop_lem_12 {d}).1) (I) :
    (fun _ : Unit => Z.rep y I) ∈ (w.G.core_arithmetic_prop_lem_12 {h | absDef_156 I h = d}).1 := by
  have fixed : (a.G.π d).1 y = y := by rwa [convex_measure_iff_lem_6, a.G.supp_eq_lem_60] at hy
  rw [← fixed, ha.convexMeasureDef_422, abs_eq_lem_1378]
  exact convex_measure_eq_zero_lem_906 _ _ _

theorem abs_le_lem_1434 {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (d : B → ℕ) :
    a.G.core_arithmetic_prop_lem_12 {d} ≤ Z.lift (w.G.core_arithmetic_prop_lem_12 {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t}) := fun y hy => by
  refine (Z.mem_lift _ y).2 fun I => w.G.matrix_linear_eq_zero_lem_30 ?_ (ha.witt_subspace_mem_of_submodule_lem hy I)
  rintro h rfl - β
  exact ⟨(polynomial_rings_le_lem_550 I h β).1, (polynomial_rings_le_lem_550 I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩

theorem abs_exists_lem_216 {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (H : Set (B → ℕ)) : Z.lift (w.G.core_arithmetic_prop_lem_12 H) ≤
    a.G.core_arithmetic_prop_lem_12 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t} := fun y hy => by
  refine convex_measure_mem_lem_484 a.G (v := y ()) fun d hd => Z.inj (funext fun I => ?_)
  have empty : {h | absDef_156 I h = d} ∩ H = ∅ := Set.eq_empty_of_forall_notMem fun h ⟨e, hh⟩ =>
    hd ⟨h, hh, fun β => e ▸ ⟨(polynomial_rings_le_lem_550 I h β).1, (polynomial_rings_le_lem_550 I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩⟩
  rw [ha.convexMeasureDef_422, abs_eq_lem_1378, ← (convex_measure_iff_lem_6 w.G).1 ((Z.mem_lift _ y).1 hy I), convex_measure_iff_lem_260, empty, matrix_linear_eq_zero_lem_1066, map_zero]
  rfl

theorem move (ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) (d : B → ℕ) : (a.G.core_arithmetic_prop_lem_12 {d}).matrixLinearDef_58 (coreArithmeticDef_584 a.T ε) ≤
    Z.lift ((w.G.core_arithmetic_prop_lem_12 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).matrixLinearDef_58 (w.U ε).1) := by
  rintro _ ⟨y, hy, rfl⟩
  have low : ∀ I, (fun _ : Unit => Z.rep (y ()) I) ∈ (w.G.core_arithmetic_prop_lem_12 {h | ∀ β, h β * p ^ j β ≤ d β}).1 := fun I => by
    refine w.G.matrix_linear_eq_zero_lem_30 ?_ (ha.witt_subspace_mem_of_submodule_lem hy I)
    rintro h rfl - β
    exact (polynomial_rings_le_lem_550 I h β).1
  have values : ∀ ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p),
      (fun _ : Unit => IsMvpolyPolySumEqZeroPred ξ fun I => (w.U ε)⁻¹.1.1 (Z.rep ((coreArithmeticDef_584 a.T ε).1 (y ())) I)) ∈
        (w.G.core_arithmetic_prop_lem_12 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).1 := fun ξ => by
    rw [polynomial_rings_eq_lem_7118, ha.val]
    refine convex_measure_mem_lem_112 w.G (f := ((w.U ε)⁻¹ * (w.U ξ)⁻¹ * w.U (ξ + ε)).1) (fun h hh h' hh' => ?_)
      (polynomial_rings_mem_lem_354 low (ξ + ε))
    obtain ⟨β, hβ⟩ := not_forall.1 hh'
    refine w.IsAbsPropPred42 ξ ε h h' β (Nat.lt_of_mul_lt_mul_right (a := p ^ j β) ?_)
    have := hh β
    rw [add_mul]
    omega
  refine (Z.mem_lift _ _).2 fun I => ⟨_, polynomial_rings_mem_lem_502 w.G values I, funext fun _ => ?_⟩
  exact LinearMap.congr_fun (congrArg Subtype.val (w.U ε).mul_inv) _
end ConvexMeasureNs84

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearConstructionNs
