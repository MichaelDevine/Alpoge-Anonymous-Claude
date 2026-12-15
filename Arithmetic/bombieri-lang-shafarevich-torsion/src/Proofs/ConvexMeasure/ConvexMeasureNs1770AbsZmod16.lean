module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770MeasurableEq82
public import Proofs.WittSubspace.MatrixLinearNs1650WittSubspaceEq
import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbsEq1138
import Proofs.ConvexMeasure.ConvexMeasureNs2146ConvexMeasureMeasurable

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {ζ : Heights.SchemesCurvesNs758 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → towerBound → ZMod (p ^ n)}

def absZmodDef_16 (z : σ → ℤ) (E : σ × Bool → towerBound → ZMod (p ^ n)) : σ × Bool → towerBound → ZMod (p ^ n)
  | (β, false) => E (β, false) + (z β : ZMod (p ^ n)) • E (β, true)
  | (β, true) => E (β, true)
def zmodDef_136 (n : ℕ) (j : σ → ℕ) (s t : σ → ℝ≥0) : (σ × Bool) × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = j q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def artinGaloisDef_1050 (ζ : Heights.SchemesCurvesNs758 W n) (j : σ → ℕ) (E : σ × Bool → towerBound → ZMod (p ^ n)) (z : σ → ℤ) (s t : σ → ℝ≥0) : W.M.F :=
  ζ (absZmodDef_16 z E) (zmodDef_136 n j s t)
private theorem zmod_eq_lem_972 (z : σ → ℤ) (s t : σ → ℝ≥0) : artinGaloisDef_1050 ζ j E z s t = ζ (absZmodDef_16 z E) (zmodDef_136 n j s t) := rfl

structure ArtinGaloisNs2300 (ζ : Heights.SchemesCurvesNs758 W n) (κ : ℝ) (j : σ → ℕ) (E : σ × Bool → towerBound → ZMod (p ^ n)) where
  ex : PolynomialRingsNs34 ζ κ
  lt : ∀ β, j β < n
  deriv_norm_eventually_lem : MatrixLinearNs1134 fun ω α => E α ω
  b : CoreArithmeticNs168 ζ κ j E

theorem convex_measure_eq_lem_5420 {m : ℕ} {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (X : MatrixLinearNs850 m Ω κ) : FilteredRingGrading.ConvexMeasureShiftNs (X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 1) (m + 1))) (X.ζ (hyp 1 1)) :=
  matrix_linear_eq_lem_1652 (p := p) (convexMeasureDef_40 1) ▸ (X.witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_eq_lem_2234 1).matrix_linear_eq_lem_3368 1

section Plane
variable {m : ℕ}
private theorem submodule_eq_lem_160 (v : IsSubmoduleIffPred42 p m) : MatrixLinearNs1468 (.span _ {v} : CoreArithmeticNs3798 p m) := .inl (Submodule.fg_span_singleton v)
private theorem convex_measure_ne_lem_88 (l : ℕ) : MatrixLinearNs1468 (hyp 1 l : CoreArithmeticNs3798 p m) := .inr (submodule_eq_lem_464 1 l)
private theorem submodule_zmod_mem_lem {l l' : ℕ} (ne : l ≠ l') : convexMeasureDef_40 l ∈ (hyp 1 l' : CoreArithmeticNs3798 p m) :=
  Submodule.subset_span ⟨l, ne, rfl⟩
private theorem convex_measure_prop_of_zmod_lem_176 (w : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {convexMeasureDef_40 0 + w • convexMeasureDef_40 1} : CoreArithmeticNs3798 p m) (hyp 1 0) := by
  obtain ⟨g, zero, off, -⟩ := matrix_linear_ne_zero_lem_734 (1 : MatrixLinearNs806 p m) w
  have statement_type_bridge : hyp g 0 = hyp 1 0 := congrArg (Submodule.span _) (Set.image_congr off)
  have := matrix_linear_eq_lem_7954 g 0
  rwa [zero, statement_type_bridge] at this
end Plane

namespace ArtinGaloisNs2300
variable (d : ArtinGaloisNs2300 ζ κ j E)
def convexMeasureDef_42 (β : σ) (z : ZMod (p ^ (j β + 1))) : ConvexMeasureCellNs8 W.M := ((d.b.X β).CombinatoricsGraphNs350 z).map (d.b.matrixLinearDef_900 β)
def convexMeasureDef_36 (β : σ) : ConvexMeasureCellNs8 W.M := ConvexMeasureCellNs8.map (d.b.matrixLinearDef_900 β) ⟨_, _, convex_measure_eq_lem_5420 (d.b.X β)⟩
structure ConvexMeasureNs538 (C : ConvexMeasureNs992 (ConvexMeasureSitesNs σ) (W.M.Sub Unit)) : Prop where
  abs_le_fld_12 : ∀ β a, C.cell {ω | a ≤ (ω β).1} = (d.convexMeasureDef_42 β 0).up.step a
  abs_le_fld_6 : ∀ β a, C.cell {ω | a ≤ -(ω β).1} = (d.convexMeasureDef_42 β 0).deriv_norm_integral_le_lem_2.step a
  abs_le_fld_10 : ∀ β a, C.cell {ω | a ≤ (ω β).2} = (d.convexMeasureDef_36 β).up.step a
  abs_le_fld_18 : ∀ β a, C.cell {ω | a ≤ -(ω β).2} = (d.convexMeasureDef_36 β).deriv_norm_integral_le_lem_2.step a
  polynomial_rings_prop_lem_2038 : ∀ S, (∀ β, (d.convexMeasureDef_42 β 0).ConvexMeasureShiftNs2 S ∧ (d.convexMeasureDef_36 β).ConvexMeasureShiftNs2 S) → C.ConvexMeasureShiftNs2 S

private abbrev Z (β : σ) (N : CoreArithmeticNs3798 p (j β)) : W.M.F := artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β) ((d.b.X β).ζ N)

private theorem convex_measure_eq_of_zmod_lem_112 (β : σ) (w : ZMod (p ^ (j β + 1))) :
    (d.convexMeasureDef_42 β w).up = d.Z β (.span _ {convexMeasureDef_40 0 + w • convexMeasureDef_40 1}) := by
  rw [← matrix_linear_eq_lem_1652]
  exact congrArg (artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β)) ((d.b.X β).zmod_eq_lem_862 w)
private theorem abs_eq_lem_1072 (β : σ) : (d.convexMeasureDef_42 β 0).up = d.Z β (.span _ {convexMeasureDef_40 0}) := by
  rw [convex_measure_eq_of_zmod_lem_112, zero_smul, add_zero]
private theorem convex_measure_eq_of_zmod_lem_292 (β : σ) (w : ZMod (p ^ (j β + 1))) : (d.convexMeasureDef_42 β w).deriv_norm_integral_le_lem_2 = d.Z β (hyp 1 0) := rfl
private theorem convex_measure_eq_lem_3578 (β : σ) : (d.convexMeasureDef_36 β).up = d.Z β (.span _ {convexMeasureDef_40 1}) := by
  rw [← matrix_linear_eq_lem_1652]
  rfl
private theorem convex_measure_eq_lem_4054 (β : σ) : (d.convexMeasureDef_36 β).deriv_norm_integral_le_lem_2 = d.Z β (hyp 1 1) := rfl

private theorem convex_measure_prop_lem_296 {β : σ} {A A' N : CoreArithmeticNs3798 p (j β)} (o : FilteredRingGrading.ConvexMeasureShiftNs ((d.b.X β).ζ A) ((d.b.X β).ζ A'))
    (h : FilteredRingGrading.WittSubspacePointsNs4 ((d.b.X β).ζ A) ((d.b.X β).ζ A') ((d.b.X β).ζ N)) :
    FilteredRingGrading.WittSubspacePointsNs4 (d.Z β A) (d.Z β A') (d.Z β N) := by
  refine ((ConvexMeasureNs826.convex_measure_eq_lem_2072 _ _ o).polynomial_rings_iff_lem_330 _).2 ?_
  rw [ConvexMeasureNs826.convex_measure_eq_lem_7356, ConvexMeasureNs826.convex_measure_eq_lem_7356]
  exact (o.polynomial_rings_iff_lem_330 _).1 h

private theorem convex_measure_prop_lem_926 {β β' : σ} (ne : β ≠ β') {A A' : CoreArithmeticNs3798 p (j β)} {N : CoreArithmeticNs3798 p (j β')} (hA : MatrixLinearNs1468 A)
    (hA' : MatrixLinearNs1468 A') (hN : MatrixLinearNs1468 N) (o : FilteredRingGrading.ConvexMeasureShiftNs (d.Z β A) (d.Z β A')) :
    FilteredRingGrading.WittSubspacePointsNs4 (d.Z β A) (d.Z β A') (d.Z β' N) := by
  refine (o.polynomial_rings_iff_lem_330 _).2 ?_
  rw [d.b.matrix_linear_eq_zero_lem_1342 β' β N A ne.symm hN hA, d.b.matrix_linear_eq_zero_lem_1342 β' β N A' ne.symm hN hA', add_zero]

private theorem convex_measure_prop_of_zmod_lem_64 {β β' : σ} (ne : β ≠ β') (w : ZMod (p ^ (j β + 1))) {N : CoreArithmeticNs3798 p (j β')} (hN : MatrixLinearNs1468 N) :
    (d.convexMeasureDef_42 β w).WittSubspacePointsNs4 (d.Z β' N) := by
  have o := (d.convexMeasureDef_42 β w).matrix_linear_eq_lem_3368
  rw [ConvexMeasureCellNs8.WittSubspacePointsNs4, convex_measure_eq_of_zmod_lem_112, convex_measure_eq_of_zmod_lem_292] at *
  exact d.convex_measure_prop_lem_926 ne (submodule_eq_lem_160 _) (convex_measure_ne_lem_88 0) hN o

private theorem convex_measure_prop_of_zmod_lem_66 (β : σ) (w : ZMod (p ^ (j β + 1))) {N : CoreArithmeticNs3798 p (j β)} (hN : MatrixLinearNs1468 N)
    (e : N ≤ hyp 1 0 ∨ convexMeasureDef_40 0 + w • convexMeasureDef_40 1 ∈ N) : (d.convexMeasureDef_42 β w).WittSubspacePointsNs4 (d.Z β N) := by
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := (d.b.X β).witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722
  have fg := Submodule.fg_span_singleton (R := ZMod (p ^ (j β + 1))) (convexMeasureDef_40 0 + w • convexMeasureDef_40 1 : IsSubmoduleIffPred42 p (j β))
  rw [ConvexMeasureCellNs8.WittSubspacePointsNs4, convex_measure_eq_of_zmod_lem_112, convex_measure_eq_of_zmod_lem_292]
  refine d.convex_measure_prop_lem_296 (witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_eq_lem_3368 (.inl fg) (convex_measure_ne_lem_88 0) (convex_measure_prop_of_zmod_lem_176 w)) ?_
  rcases e with e | e
  · exact witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_lem_2440 fg (submodule_eq_lem_464 1 0) (convex_measure_prop_of_zmod_lem_176 w) hN (.inr e)
  · exact witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_lem_216 fg (submodule_eq_lem_464 1 0) (convex_measure_prop_of_zmod_lem_176 w) hN
      (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 e))

private theorem matrix_linear_mem_lem_14 : FilteredRingGrading.ConvexMeasureNs1104 (fun α : σ × Bool => d.Z α.1 (.span _ {convexMeasureDef_40 α.2.toNat}))
    fun α => d.Z α.1 (hyp 1 α.2.toNat) := by
  have frame := fun β => (d.b.X β).witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_eq_lem_2234 1
  have matrix_linear_eq_lem_3368 := fun α : σ × Bool => ConvexMeasureNs826.convex_measure_eq_lem_2072 _ (d.b.matrixLinearDef_900 α.1 Unit) ((frame α.1).matrix_linear_eq_lem_3368 α.2.toNat)
  refine ⟨matrix_linear_eq_lem_3368, fun ⟨β, b⟩ ⟨β', b'⟩ => ?_⟩
  rcases eq_or_ne β β' with rfl | ne
  · exact ((frame β).polynomial_rings_prop_lem_2038 b.toNat b'.toNat).imp (d.convex_measure_prop_lem_296 ((frame β).matrix_linear_eq_lem_3368 _)) (d.convex_measure_prop_lem_296 ((frame β).matrix_linear_eq_lem_3368 _))
  · exact ⟨d.convex_measure_prop_lem_926 ne (submodule_eq_lem_160 _) (convex_measure_ne_lem_88 _) (submodule_eq_lem_160 _) (matrix_linear_eq_lem_3368 (β, b)),
      d.convex_measure_prop_lem_926 ne (submodule_eq_lem_160 _) (convex_measure_ne_lem_88 _) (convex_measure_ne_lem_88 _) (matrix_linear_eq_lem_3368 (β, b))⟩

theorem convex_measure_eq_lem_7418 : ∃ C, d.ConvexMeasureNs538 C := by
  obtain ⟨C, coord, polynomial_rings_prop_lem_2038⟩ := d.matrix_linear_mem_lem_14.convex_measure_eq_lem_7418
  let π : (σ × Bool → ℝ) → ConvexMeasureSitesNs σ := fun x β => (x (β, false), x (β, true))
  have measurable_exp_eq_of_cont_lem_2 : Measurable π := by fun_prop
  refine ⟨C.tensorLiouvilleDef_10 π measurable_exp_eq_of_cont_lem_2, fun β a => ?_, fun β a => (coord (β, false) a).2, fun β a => ?_,
    fun β a => (coord (β, true) a).2, fun S hS E hE => polynomial_rings_prop_lem_2038 S (fun ⟨β, b⟩ => ?_) _ (measurable_exp_eq_of_cont_lem_2 hE)⟩
  · exact d.abs_eq_lem_1072 β ▸ (coord (β, false) a).1
  · exact d.convex_measure_eq_lem_3578 β ▸ (coord (β, true) a).1
  · have abs_le_lem_984 := hS β
    rw [ConvexMeasureCellNs8.ConvexMeasureShiftNs2, ConvexMeasureCellNs8.ConvexMeasureShiftNs2, abs_eq_lem_1072, convex_measure_eq_lem_3578] at abs_le_lem_984
    cases b
    exacts [abs_le_lem_984.1, abs_le_lem_984.2]
def C : ConvexMeasureNs992 (ConvexMeasureSitesNs σ) (W.M.Sub Unit) := d.convex_measure_eq_lem_7418.choose
theorem convex_measure_eq_lem_5328 : d.ConvexMeasureNs538 d.C := d.convex_measure_eq_lem_7418.choose_spec

include d in
theorem zmod_eq_lem_374 (z : σ → ℤ) : MatrixLinearNs1134 fun ω α => absZmodDef_16 z E α ω := by
  let wittSubspaceDef_454 : (σ → ℤ) → (σ × Bool → ZMod (p ^ n)) → σ × Bool → ZMod (p ^ n) := fun z x α =>
    if α.2 then x α else x α + z α.1 * x (α.1, true)
  have inv : ∀ z z' x, z + z' = 0 → wittSubspaceDef_454 z (wittSubspaceDef_454 z' x) = x := fun z z' x e => funext fun ⟨β, b⟩ => by
    have : (z β : ZMod (p ^ n)) + z' β = 0 := by rw [← Int.cast_add, ← Pi.add_apply, e, Pi.zero_apply, Int.cast_zero]
    cases b
    · simp only [wittSubspaceDef_454, Bool.false_eq_true, ite_false, ite_true]
      linear_combination x (β, true) * this
    · simp [wittSubspaceDef_454]
  let e : (σ × Bool → ZMod (p ^ n)) ≃ (σ × Bool → ZMod (p ^ n)) :=
    ⟨wittSubspaceDef_454 z, wittSubspaceDef_454 (-z), fun x => inv _ _ x (neg_add_cancel z), fun x => inv _ _ x (add_neg_cancel z)⟩
  convert d.deriv_norm_eventually_lem.comp (convex_measure_eq_lem_4216 e) using 1
  ext ω ⟨β, b⟩
  cases b <;> simp [absZmodDef_16, e, wittSubspaceDef_454]

private theorem convex_measure_eq_lem_4586 (z : σ → ℤ) (β : σ) (b : Bool) {s t : σ → ℝ≥0}
    (e : ∀ α : σ × Bool, (if α.2 then t α.1 else s α.1) = if α = (β, b) then 1 else 0) :
    artinGaloisDef_1050 ζ j E z s t = ζ (fun _ : Unit => absZmodDef_16 z E (β, b)) (Pi.single ((), ⟨j β, d.lt β⟩) 1) := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  let i : Unit ↪ σ × Bool := ⟨fun _ => (β, b), fun _ _ _ => rfl⟩
  rw [zmod_eq_lem_972, zeta.sub _ i _ (d.zmod_eq_lem_374 z) fun q hq => ?_]
  · refine congrArg _ (funext fun ⟨⟨⟩, k⟩ => ?_)
    change zmodDef_136 n j s t ((β, b), k) = _
    rw [zmodDef_136, e, ite_eq_left rfl]
    simp only [Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, true_and]
  · have ne : q.1 ≠ (β, b) := fun h => hq ⟨(), h.symm⟩
    simp only [zmodDef_136, e, ite_eq_right ne, ite_self]

theorem convex_measure_eq_lem_4776 (z : σ → ℤ) (β : σ) : artinGaloisDef_1050 ζ j E z (Pi.single β 1) 0 = (d.convexMeasureDef_42 β (z β)).up := by
  have line := d.b.zmod_le_fld_2 β (z β) ⟨j β, d.lt β⟩ le_rfl
  rw [zmod_eq_lem_752 (d.lt β), map_intCast, matrix_linear_eq_lem_1652] at line
  rw [d.convex_measure_eq_lem_4586 z β false fun ⟨β', b⟩ => by cases b <;> simp [Pi.single_apply], convex_measure_eq_of_zmod_lem_112]
  exact line.symm
theorem convex_measure_lt_lem_220 (z : σ → ℤ) (β : σ) : artinGaloisDef_1050 ζ j E z 0 (Pi.single β 1) = (d.convexMeasureDef_36 β).up := by
  rw [d.convex_measure_eq_lem_4586 z β true fun ⟨β', b⟩ => by cases b <;> simp [Pi.single_apply]]
  exact (d.b.abelianHeightsDef_790 β ⟨j β, d.lt β⟩ le_rfl).symm
include d in
theorem convex_measure_eq_lem_5048 (z : σ → ℤ) (s t s' t' : σ → ℝ≥0) :
    artinGaloisDef_1050 ζ j E z (s + s') (t + t') = artinGaloisDef_1050 ζ j E z s t ⊞₂ artinGaloisDef_1050 ζ j E z s' t' := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [zmod_eq_lem_972, zmod_eq_lem_972, zmod_eq_lem_972, ← zeta.add _ _ _ (d.zmod_eq_lem_374 z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [zmodDef_136, Pi.add_apply]
  split_ifs <;> simp
include d in
private theorem convex_measure_eq_lem_250 (z : σ → ℤ) (c : ℝ≥0) (s t : σ → ℝ≥0) :
    artinGaloisDef_1050 ζ j E z (c • s) (c • t) = c • artinGaloisDef_1050 ζ j E z s t := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [zmod_eq_lem_972, zmod_eq_lem_972, ← zeta.smul _ _ _ (d.zmod_eq_lem_374 z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [zmodDef_136, Pi.smul_apply]
  split_ifs <;> simp

private theorem convex_measure_prop_lem_770 (z : σ → ℤ) {P : (σ → ℝ≥0) → (σ → ℝ≥0) → W.M.F → Prop} (zero : P 0 0 0)
    (add : ∀ s t y s' t' y', P s t y → P s' t' y' → P (s + s') (t + t') (y ⊞₂ y'))
    (left : ∀ β c, P (Pi.single β c) 0 (c • (d.convexMeasureDef_42 β (z β)).up))
    (right : ∀ β c, P 0 (Pi.single β c) (c • (d.convexMeasureDef_36 β).up)) (s t : σ → ℝ≥0) : P s t (artinGaloisDef_1050 ζ j E z s t) := by
  have origin : artinGaloisDef_1050 ζ j E z 0 0 = 0 := by simpa using d.convex_measure_eq_lem_250 z 0 0 0
  have sum : ∀ s t s' t', P s t (artinGaloisDef_1050 ζ j E z s t) → P s' t' (artinGaloisDef_1050 ζ j E z s' t') →
      P (s + s') (t + t') (artinGaloisDef_1050 ζ j E z (s + s') (t + t')) := fun s t s' t' h h' =>
    d.convex_measure_eq_lem_5048 z s t s' t' ▸ add _ _ _ _ _ _ h h'
  have left' : P s 0 (artinGaloisDef_1050 ζ j E z s 0) := by
    induction s using Pi.single_induction with
    | zero => rwa [origin]
    | add s s' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := left β c
      rwa [← d.convex_measure_eq_lem_4776 z β, ← d.convex_measure_eq_lem_250, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  have right' : P 0 t (artinGaloisDef_1050 ζ j E z 0 t) := by
    induction t using Pi.single_induction with
    | zero => rwa [origin]
    | add t t' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := right β c
      rwa [← d.convex_measure_lt_lem_220 z β, ← d.convex_measure_eq_lem_250, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  simpa only [add_zero, zero_add] using sum _ _ _ _ left' right'

theorem convex_measure_prop_of_zmod_lem_20 (β : σ) (w : ZMod (p ^ (j β + 1))) (z : σ → ℤ) {s t : σ → ℝ≥0} (hs : s β = 0) :
    (d.convexMeasureDef_42 β w).WittSubspacePointsNs4 (artinGaloisDef_1050 ζ j E z s t) := by
  have o := (d.convexMeasureDef_42 β w).matrix_linear_eq_lem_3368
  refine d.convex_measure_prop_lem_770 z (P := fun s _ y => s β = 0 → (d.convexMeasureDef_42 β w).WittSubspacePointsNs4 y) (fun _ => o.convex_measure_eq_lem_7012 0)
    (fun s _ _ s' _ _ h h' e => ?_) (fun β' c e => ?_) (fun β' c _ => o.convex_measure_eq_lem_3316 ?_ c) s t hs
  · obtain ⟨e₁, e₂⟩ := add_eq_zero.1 e
    exact o.convex_measure_eq_lem_6714 (h e₁) (h' e₂)
  · rcases eq_or_ne β β' with rfl | ne
    · obtain rfl : c = 0 := by simpa using e
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
      exact o.convex_measure_eq_lem_7012 0
    · exact o.convex_measure_eq_lem_3316 (d.convex_measure_eq_of_zmod_lem_112 β' _ ▸ d.convex_measure_prop_of_zmod_lem_64 ne w (submodule_eq_lem_160 _)) c
  · rw [convex_measure_eq_lem_3578]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.convex_measure_prop_of_zmod_lem_66 β w (submodule_eq_lem_160 _)
        (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 (submodule_zmod_mem_lem one_ne_zero)))
    · exact d.convex_measure_prop_of_zmod_lem_64 ne w (submodule_eq_lem_160 _)
theorem convex_measure_prop_lem_1698 {β β' : σ} (h : β ≠ β') (w w') :
    (d.convexMeasureDef_42 β w).WittSubspacePointsNs4 (d.convexMeasureDef_42 β' w').up ∧ (d.convexMeasureDef_42 β w).WittSubspacePointsNs4 (d.convexMeasureDef_42 β' w').deriv_norm_integral_le_lem_2 :=
  ⟨d.convex_measure_eq_of_zmod_lem_112 β' w' ▸ d.convex_measure_prop_of_zmod_lem_64 h w (submodule_eq_lem_160 _), d.convex_measure_prop_of_zmod_lem_64 h w (convex_measure_ne_lem_88 0)⟩

private theorem convex_measure_iff_lem_296 : ∃ f g : σ → Lp ℝ 2 d.C.ν, ∀ β,
    ((f β =ᵐ[d.C.ν] fun ω => (ω β).1) ∧ d.C.core_arithmetic_eq_of_matrix_lem_476 (f β) = (d.convexMeasureDef_42 β 0).up ∧ d.C.core_arithmetic_eq_of_matrix_lem_476 (-f β) = (d.convexMeasureDef_42 β 0).deriv_norm_integral_le_lem_2) ∧
      (g β =ᵐ[d.C.ν] fun ω => (ω β).2) ∧ d.C.core_arithmetic_eq_of_matrix_lem_476 (g β) = (d.convexMeasureDef_36 β).up ∧ d.C.core_arithmetic_eq_of_matrix_lem_476 (-g β) = (d.convexMeasureDef_36 β).deriv_norm_integral_le_lem_2 := by
  choose f hf using fun β => ConvexMeasureNs2146.convex_measure_eq_of_measurable_abs_lem_2 d.C (g := fun ω => (ω β).1) (by fun_prop)
    fun a => ⟨d.convex_measure_eq_lem_5328.abs_le_fld_12 β a, d.convex_measure_eq_lem_5328.abs_le_fld_6 β a⟩
  choose g hg using fun β => ConvexMeasureNs2146.convex_measure_eq_of_measurable_abs_lem_2 d.C (g := fun ω => (ω β).2) (by fun_prop)
    fun a => ⟨d.convex_measure_eq_lem_5328.abs_le_fld_10 β a, d.convex_measure_eq_lem_5328.abs_le_fld_18 β a⟩
  exact ⟨f, g, fun β => ⟨hf β, hg β⟩⟩

private theorem abs_le_lem_252 (β : σ) (a : ℝ) :
    d.C.cell {ω | a ≤ polynomial_rings_eq_lem_2610 ω β} = (d.Z β (.span _ {convexMeasureDef_40 0} ⊔ .span _ {convexMeasureDef_40 1})).step a ∧
      d.C.cell {ω | a ≤ -polynomial_rings_eq_lem_2610 ω β} = (d.Z β (hyp 1 0 ⊓ hyp 1 1)).step a := by
  obtain ⟨f, g, h⟩ := d.convex_measure_iff_lem_296
  obtain ⟨⟨coreArithmeticDef_570, matrixLinearDef_580, fd⟩, eg, det_eq_lem_344, tac_step_4⟩ := h β
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := (d.b.X β).witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722
  have measurable_exp_eq_of_cont_lem_2 : Measurable fun ω : ConvexMeasureSitesNs σ => polynomial_rings_eq_lem_2610 ω β := (measurable_pi_apply β).comp measurable_abs_eq_lem
  have e : ⇑(f β + g β) =ᵐ[d.C.ν] fun ω => polynomial_rings_eq_lem_2610 ω β := (Lp.coeFn_add _ _).trans (coreArithmeticDef_570.add eg)
  have le : (.span _ {convexMeasureDef_40 1} : CoreArithmeticNs3798 p (j β)) ≤ hyp 1 0 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (submodule_zmod_mem_lem one_ne_zero)
  have le' : (.span _ {convexMeasureDef_40 0} : CoreArithmeticNs3798 p (j β)) ≤ hyp 1 1 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (submodule_zmod_mem_lem zero_ne_one)
  constructor
  · rw [← d.C.abs_le_of_measurable_lem_14 _ measurable_exp_eq_of_cont_lem_2 e, d.C.convex_measure_eq_lem_2026, matrixLinearDef_580, det_eq_lem_344, abs_eq_lem_1072, convex_measure_eq_lem_3578, ← ConvexMeasureNs826.convex_measure_eq_lem_1150,
      witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_eq_of_disjoint_lem_4 (submodule_eq_lem_160 (convexMeasureDef_40 0)) (submodule_eq_lem_160 _) ((matrix_linear_eq_lem_7954 1 0).disjoint.mono_right le)]
  · rw [← d.C.abs_le_of_measurable_lem_14 _ measurable_exp_eq_of_cont_lem_2.fun_neg ((Lp.coeFn_neg _).trans e.neg), neg_add, d.C.convex_measure_eq_lem_2026, fd, tac_step_4, convex_measure_eq_of_zmod_lem_292, convex_measure_eq_lem_4054,
      ← ConvexMeasureNs826.convex_measure_eq_lem_1150, witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_eq_lem_7054 (convex_measure_ne_lem_88 0) (convex_measure_ne_lem_88 1)
        ((matrix_linear_eq_lem_7954 1 0).codisjoint.symm.mono_right le')]

theorem convex_measure_prop_of_measurable_zmod_lem_16 (β : σ) (w : ZMod (p ^ (j β + 1))) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    (d.convexMeasureDef_42 β w).ConvexMeasureShiftNs2 (d.C.cell (polynomial_rings_eq_lem_2610 ⁻¹' F)) := by
  have CombinatoricsGraphNs350 : ∀ β', MatrixLinearNs1468 (.span _ {convexMeasureDef_40 0} ⊔ .span _ {convexMeasureDef_40 1} : CoreArithmeticNs3798 p (j β')) := fun _ => (submodule_eq_lem_160 _).abs_eq_lem_14 (submodule_eq_lem_160 _)
  have IsCombinatoricsGraphLtPred14 : ∀ β', MatrixLinearNs1468 (hyp 1 0 ⊓ hyp 1 1 : CoreArithmeticNs3798 p (j β')) := fun _ => (convex_measure_ne_lem_88 0).convex_measure_prop_lem_8 (convex_measure_ne_lem_88 1)
  refine (d.convexMeasureDef_42 β w).matrix_linear_eq_lem_3368.abs_eq_lem_1138.convex_measure_mem_of_measurable_abs_lem d.C measurable_abs_eq_lem (fun β' a => ?_) (fun β' a => ?_) hF
  · rw [(d.abs_le_lem_252 β' a).1]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.convex_measure_prop_of_zmod_lem_66 β w (CombinatoricsGraphNs350 β) (.inr (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
        (Submodule.smul_mem _ w (Submodule.mem_span_singleton_self _)))) a
    · exact d.convex_measure_prop_of_zmod_lem_64 ne w (CombinatoricsGraphNs350 β') a
  · rw [(d.abs_le_lem_252 β' a).2]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.convex_measure_prop_of_zmod_lem_66 β w (IsCombinatoricsGraphLtPred14 β) (.inl inf_le_left) a
    · exact d.convex_measure_prop_of_zmod_lem_64 ne w (IsCombinatoricsGraphLtPred14 β') a
theorem abs_le_lem_2144 (s t : σ → ℝ≥0) (c : ℝ) : (artinGaloisDef_1050 ζ j E 0 s t).step c = d.C.cell {ω | c ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 s t ω} := by
  obtain ⟨f, g, h⟩ := d.convex_measure_iff_lem_296
  have level : ∃ u : Lp ℝ 2 d.C.ν, u =ᵐ[d.C.ν] matrix_linear_prop_of_mvpoly_poly_lem_16 s t ∧ d.C.core_arithmetic_eq_of_matrix_lem_476 u = artinGaloisDef_1050 ζ j E 0 s t := by
    refine d.convex_measure_prop_lem_770 0 (P := fun s t y => ∃ u : Lp ℝ 2 d.C.ν, u =ᵐ[d.C.ν] matrix_linear_prop_of_mvpoly_poly_lem_16 s t ∧ d.C.core_arithmetic_eq_of_matrix_lem_476 u = y)
      ⟨0, (Lp.coeFn_zero ..).trans (.of_forall fun ω => by simp [matrix_linear_prop_of_mvpoly_poly_lem_16]), d.C.convex_measure_eq_zero_lem_44⟩ ?_ (fun β c => ?_)
      (fun β c => ?_) s t
    · rintro s t _ s' t' _ ⟨u, norm_sum_le_lem_4, rfl⟩ ⟨u', h_step_hyp_26254, rfl⟩
      refine ⟨u + u', ((Lp.coeFn_add _ _).trans (norm_sum_le_lem_4.add h_step_hyp_26254)).trans (.of_forall fun ω => ?_), d.C.convex_measure_eq_lem_2026 u u'⟩
      simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, Pi.add_apply, NNReal.coe_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun β _ => by ring
    · refine ⟨(c : ℝ) • f β, ?_, by rw [d.C.convex_measure_eq_lem_2470, (h β).1.2.1, Pi.zero_apply, Int.cast_zero]⟩
      filter_upwards [Lp.coeFn_smul (c : ℝ) (f β), (h β).1.1] with ω e e'
      simp [e, e', matrix_linear_prop_of_mvpoly_poly_lem_16, Pi.single_apply, apply_ite NNReal.toReal]
    · refine ⟨(c : ℝ) • g β, ?_, by rw [d.C.convex_measure_eq_lem_2470, (h β).2.2.1]⟩
      filter_upwards [Lp.coeFn_smul (c : ℝ) (g β), (h β).2.1] with ω e e'
      simp [e, e', matrix_linear_prop_of_mvpoly_poly_lem_16, Pi.single_apply, apply_ite NNReal.toReal]
  obtain ⟨u, norm_sum_le_lem_4, hu⟩ := level
  rw [← hu, d.C.abs_le_of_measurable_lem_14 u (measurable_eq_lem_82 s t) norm_sum_le_lem_4]

include d in
private theorem convex_measure_eq_lem_2488 (z : σ → ℤ) (β : σ) (c : ℤ) {s t : σ → ℝ≥0} (h : s β ≤ t β) :
    artinGaloisDef_1050 ζ j E (z + Pi.single β c) s t = artinGaloisDef_1050 ζ j E z s t := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [zmod_eq_lem_972, zmod_eq_lem_972, ← zeta.wittSubspaceDef_454 (absZmodDef_16 z E) _ (β, false) (β, true) 1 c (by simp) isUnit_one (d.zmod_eq_lem_374 z) fun m => ?_]
  · refine congrArg (ζ · _) (funext fun ⟨β', b⟩ => funext fun ω => ?_)
    cases b
    · rcases eq_or_ne β' β with rfl | ne
      · simp [absZmodDef_16, add_mul, add_assoc]
      · simp [absZmodDef_16, ne]
    · simp [absZmodDef_16]
  · refine Finset.sum_le_sum fun i _ => ?_
    simp only [zmodDef_136, Bool.false_eq_true, ite_false, ite_true]
    split_ifs
    exacts [h, le_rfl, le_rfl]
include d in
theorem polynomial_rings_exists_lem (z : σ → ℤ) {s t : σ → ℝ≥0} (h : s ≤ t) : artinGaloisDef_1050 ζ j E z s t = artinGaloisDef_1050 ζ j E 0 s t := by
  have shift : ∀ z', artinGaloisDef_1050 ζ j E (z' + z) s t = artinGaloisDef_1050 ζ j E z' s t := by
    induction z using Pi.single_induction with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => exact fun z' => by rw [← add_assoc, h₂, h₁]
    | single β c => exact fun z' => d.convex_measure_eq_lem_2488 z' β c (h β)
  simpa using shift 0
include d in
theorem move (z : σ → ℤ) : ∃ g : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, matrixLinearDef_900 (g S) = matrixLinearDef_900 S) ∧
    ∀ s t c, g ((artinGaloisDef_1050 ζ j E 0 s t).step c) = (artinGaloisDef_1050 ζ j E z s t).step c := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  obtain ⟨g, hg⟩ := conj' (d.zmod_eq_lem_374 0).1 (d.zmod_eq_lem_374 z).1 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 (d.zmod_eq_lem_374 0) (d.zmod_eq_lem_374 z))
  have frame : (fun α => convex_measure_eq_lem_1760 g (absZmodDef_16 0 E α)) = absZmodDef_16 z E := funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  refine ⟨(convexMeasureDef_806 ⟨W.act, W.prop_fld_1460⟩ g).1, W.prop_fld_1460 g Unit, fun s t c => ?_⟩
  rw [zmod_eq_lem_972, zmod_eq_lem_972, ← frame, ← zeta.zmod_eq_lem_226 _ _ g (d.zmod_eq_lem_374 0)]
  rfl
end ArtinGaloisNs2300

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
