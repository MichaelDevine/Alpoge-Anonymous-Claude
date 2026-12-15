module

public import Proofs.CoreArithmetic.CoreArithmeticNs3614GoodPolynomialRingsDvd

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
variable {B V : Type} {D : ConvexMeasureNs2180 B}

def coreArithmeticDef_2916 (D : ConvexMeasureNs2180 B) : Q D → EuclideanPlaneR2 := Sum.elim D.pos (Sum.elim (fun j => D.pos (D.convexMeasureDef_372 j)) D.tensorLiouvilleDef_130)

open Classical in
def IsAbsExistsPred304 (V : Type) [Fintype V] (r : Q D → Prop) : Finset (V ⊕ Q D) := {p | ∃ q, p = .inr q ∧ r q}

variable [Fintype V] {r r' : Q D → Prop}

@[simp] theorem core_arithmetic_iff_lem_814 (v : V) : (Sum.inl v : V ⊕ Q D) ∉ IsAbsExistsPred304 V r := by simp [IsAbsExistsPred304]
@[simp] theorem core_arithmetic_iff_lem_92 {q : Q D} : (Sum.inr q : V ⊕ Q D) ∈ IsAbsExistsPred304 V r ↔ r q := by simp [IsAbsExistsPred304]

theorem abs_subset_lem_28 (h : ∀ q, r q → r' q) : IsAbsExistsPred304 V r ⊆ IsAbsExistsPred304 V r' := by
  rintro (v | q) hp
  · exact absurd hp (core_arithmetic_iff_lem_814 v)
  · exact core_arithmetic_iff_lem_92.2 (h q (core_arithmetic_iff_lem_92.1 hp))

theorem abs_eq_lem_1288 (y : V → EuclideanPlaneR2) : D.coreArithmeticDef_1124 y '' (IsAbsExistsPred304 V r : Finset _) = coreArithmeticDef_2916 D '' {q | r q} := by
  ext x
  constructor
  · rintro ⟨v | q, hp, rfl⟩
    · exact absurd hp (core_arithmetic_iff_lem_814 v)
    · exact ⟨q, core_arithmetic_iff_lem_92.1 hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨.inr q, core_arithmetic_iff_lem_92.2 hq, rfl⟩

theorem abs_eq_lem_870 (r : Q D → Prop) : Bornology.IsBounded (coreArithmeticDef_2916 D '' {q | r q}) := (Set.toFinite _).isBounded

theorem abs_eq_lem_1112 (b : B) : Bornology.IsBounded (D.mvpoly_poly_val_exists_lem b) :=
  (Set.toFinite (D.pos '' {a | D.node a = b})).isBounded

theorem abs_eq_lem_38 (b : B) : coreArithmeticDef_2916 D '' {q | q.isLeft ∧ polynomial_rings_dvd_of_mvpoly_poly_lem D q = b} = D.mvpoly_poly_val_exists_lem b := by
  ext x
  constructor
  · rintro ⟨a | j, hq, rfl⟩
    · exact ⟨a, hq.2, rfl⟩
    · simp at hq
  · rintro ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨rfl, ha⟩, rfl⟩

theorem matrix_abs_eq_zero_lem_10 (j : D.J) : integralDef_36 (coreArithmeticDef_2916 D '' {q | q = .inr (.inl j) ∨ q = .inr (.inr j)}) = D.mvpolyPolySuppDef j := by
  rw [ConvexMeasureNs2180.mvpolyPolySuppDef, ← convex_measure_eq_lem_4960, convex_measure_eq_lem_5086]
  congr 1
  rw [show {q : Q D | q = .inr (.inl j) ∨ q = .inr (.inr j)} = {.inr (.inl j), .inr (.inr j)} from rfl,
    Set.image_pair, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
  rfl

theorem abs_eq_zero_lem_460 (q₀ : Q D) : integralDef_36 (coreArithmeticDef_2916 D '' {q | q = q₀}) = 0 := by
  rw [show {q : Q D | q = q₀} = {q₀} from rfl, Set.image_singleton, convex_measure_eq_zero_lem_936]

theorem abs_le_lem_1818 [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.CoreArithmeticNs3170 ε γ₀) (i : D.C) :
    integralDef_36 (coreArithmeticDef_2916 D '' {q | coreArithmeticDef_1098 D q = some i}) ≤ integralDef_36 (D.pos '' {a | D.val_fld_1856 a = some i}) := by
  refine abs_le_lem_514 ?_ (Set.toFinite _).isBounded
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact ⟨a, hq, rfl⟩
  · exact ⟨D.convexMeasureDef_372 j, (hD.prop_fld_1060 j).trans hq, rfl⟩
  · exact nomatch hq

theorem abs_le_lem_916 [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.CoreArithmeticNs3170 ε γ₀) {b : B} (h : ∀ q, r q → polynomial_rings_dvd_of_mvpoly_poly_lem D q = b) :
    integralDef_36 (coreArithmeticDef_2916 D '' {q | r q}) ≤ integralDef_36 (D.mvpoly_poly_val_exists_lem b) := by
  rw [← convex_measure_eq_lem_2460 (abs_eq_lem_1112 b)]
  refine abs_le_lem_514 ?_ (isBounded_convexHull.2 (abs_eq_lem_1112 b))
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨a, h _ hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨D.convexMeasureDef_372 j, h _ hq, rfl⟩
  · exact h _ hq ▸ hD.abs_mem_lem_370 j

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3614
