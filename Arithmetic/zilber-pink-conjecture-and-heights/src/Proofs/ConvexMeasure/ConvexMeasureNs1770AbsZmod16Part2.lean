module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770MeasurableEq82Part2
public import Proofs.WittSubspace.MatrixLinearNs1650WittSubspaceEqPart2
import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearEqPart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbsEq1138Part2
import Proofs.ConvexMeasure.ConvexMeasureNs2146ConvexMeasureMeasurablePart2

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
def artinGaloisDef_1050 (ζ : Heights.SchemesCurvesNs758 W n) (j : σ → ℕ) (E : σ × Bool → towerBound → ZMod (p ^ n)) (z : σ → ℤ)
    (s t : σ → ℝ≥0) : W.M.F :=
  ζ (absZmodDef_16 z E) (zmodDef_136 n j s t)
private theorem zmod_eq_lem_972 (z : σ → ℤ) (s t : σ → ℝ≥0) :
    artinGaloisDef_1050 ζ j E z s t = ζ (absZmodDef_16 z E) (zmodDef_136 n j s t) := rfl
structure ArtinGaloisNs2300 (ζ : Heights.SchemesCurvesNs758 W n) (κ : ℝ) (j : σ → ℕ) (E : σ × Bool → towerBound → ZMod (p ^ n)) where
  ex : PolynomialRingsNs34 ζ κ
  lt : ∀ β, j β < n
  deriv_norm_eventually_lem : MatrixLinearNs1134 fun ω α => E α ω
  b : CoreArithmeticNs168 ζ κ j E

theorem convex_measure_eq_lem_5420 {m : ℕ} {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (X : MatrixLinearNs850 m Ω κ) :
    FilteredRingGrading.ConvexMeasureShiftNs (X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 1) (m + 1))) (X.ζ (hyp 1 1)) := by
  rw [matrix_linear_eq_lem_1652]
  exact (X.witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_eq_lem_2234 1).matrix_linear_eq_lem_3368 1
section Plane
variable {m : ℕ}
private theorem submodule_eq_lem_160 (v : IsSubmoduleIffPred42 p m) : MatrixLinearNs1468 (.span _ {v} : CoreArithmeticNs3798 p m) :=
  .inl (Submodule.fg_span_singleton _)
private theorem convex_measure_ne_lem_88 (l : ℕ) : MatrixLinearNs1468 (hyp 1 l : CoreArithmeticNs3798 p m) := .inr (submodule_eq_lem_464 1 l)
private theorem submodule_zmod_mem_lem {l l' : ℕ} (ne : l ≠ l') : convexMeasureDef_40 l ∈ (hyp 1 l' : CoreArithmeticNs3798 p m) :=
  Submodule.subset_span ⟨l, ne, rfl⟩
private theorem convex_measure_prop_of_zmod_lem_176 (w : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {convexMeasureDef_40 0 + w • convexMeasureDef_40 1} : CoreArithmeticNs3798 p m) (hyp 1 0) := by
  have c : IsCompl (.span _ {convexMeasureDef_40 0} : CoreArithmeticNs3798 p m) (hyp 1 0) := matrix_linear_eq_lem_7954 1 0
  have h1 : w • convexMeasureDef_40 1 ∈ (hyp 1 0 : CoreArithmeticNs3798 p m) := Submodule.smul_mem _ w (submodule_zmod_mem_lem one_ne_zero)
  refine ⟨Submodule.disjoint_def.2 fun _ core_arithmetic_eq_lem_15176 hv' => ?_, codisjoint_iff.2 (top_unique ?_)⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 core_arithmetic_eq_lem_15176
    have := c.disjoint.le_bot ⟨Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _),
      by simpa using Submodule.sub_mem _ hv' (Submodule.smul_mem _ a h1)⟩
    simp at this; simp [this]
  · rw [← c.sup_eq_top]
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right
    have := Submodule.sub_mem _
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (convexMeasureDef_40 0 + w • convexMeasureDef_40 1)))
      (Submodule.mem_sup_right (S := (.span _ {convexMeasureDef_40 0 + w • convexMeasureDef_40 1} : CoreArithmeticNs3798 p m)) h1)
    simpa using this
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
  change artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β) ((d.b.X β).CombinatoricsGraphNs350 w).up = _
  rw [MatrixLinearNs850.zmod_eq_lem_862, matrix_linear_eq_lem_1652]
private theorem abs_eq_lem_1072 (β : σ) : (d.convexMeasureDef_42 β 0).up = d.Z β (.span _ {convexMeasureDef_40 0}) := by
  simp [convex_measure_eq_of_zmod_lem_112]
private theorem convex_measure_eq_of_zmod_lem_292 (β : σ) (w : ZMod (p ^ (j β + 1))) : (d.convexMeasureDef_42 β w).deriv_norm_integral_le_lem_2 = d.Z β (hyp 1 0) := rfl
private theorem convex_measure_eq_lem_3578 (β : σ) : (d.convexMeasureDef_36 β).up = d.Z β (.span _ {convexMeasureDef_40 1}) := by
  change artin_galois_eq_lem_1890 (d.b.matrixLinearDef_900 β) ((d.b.X β).ζ (mvpolyPolyDef_42 (convexMeasureDef_40 1) (j β + 1))) = _
  rw [matrix_linear_eq_lem_1652]
private theorem convex_measure_eq_lem_4054 (β : σ) : (d.convexMeasureDef_36 β).deriv_norm_integral_le_lem_2 = d.Z β (hyp 1 1) := rfl
private theorem convex_measure_prop_lem_296 {β : σ} {A A' N : CoreArithmeticNs3798 p (j β)} (o : FilteredRingGrading.ConvexMeasureShiftNs ((d.b.X β).ζ A) ((d.b.X β).ζ A'))
    (h : FilteredRingGrading.WittSubspacePointsNs4 ((d.b.X β).ζ A) ((d.b.X β).ζ A') ((d.b.X β).ζ N)) :
    FilteredRingGrading.WittSubspacePointsNs4 (d.Z β A) (d.Z β A') (d.Z β N) := by
  refine ((ConvexMeasureNs826.convex_measure_eq_lem_2072 _ _ o).polynomial_rings_iff_lem_330 _).2 ?_
  rw [ConvexMeasureNs826.convex_measure_eq_lem_7356, ConvexMeasureNs826.convex_measure_eq_lem_7356]
  exact (o.polynomial_rings_iff_lem_330 _).1 h
private theorem convex_measure_prop_lem_926 {β β' : σ} (ne : β ≠ β') {A A' : CoreArithmeticNs3798 p (j β)} {N : CoreArithmeticNs3798 p (j β')}
    (hA : MatrixLinearNs1468 A) (hA' : MatrixLinearNs1468 A') (hN : MatrixLinearNs1468 N) (o : FilteredRingGrading.ConvexMeasureShiftNs (d.Z β A) (d.Z β A')) :
    FilteredRingGrading.WittSubspacePointsNs4 (d.Z β A) (d.Z β A') (d.Z β' N) := by
  refine (o.polynomial_rings_iff_lem_330 _).2 ?_
  rw [convex_measure_eq_lem_500, d.b.matrix_linear_eq_zero_lem_1342 β β' A N ne hA hN, convex_measure_eq_lem_500, d.b.matrix_linear_eq_zero_lem_1342 β β' A' N ne hA' hN, add_zero]
private theorem convex_measure_prop_of_zmod_lem_64 {β β' : σ} (ne : β ≠ β') (w : ZMod (p ^ (j β + 1)))
    {N : CoreArithmeticNs3798 p (j β')} (hN : MatrixLinearNs1468 N) :
    (d.convexMeasureDef_42 β w).WittSubspacePointsNs4 (d.Z β' N) := by
  exact d.convex_measure_prop_lem_926 ne (submodule_eq_lem_160 _) (convex_measure_ne_lem_88 0) hN (d.convexMeasureDef_42 β w).matrix_linear_eq_lem_3368
private theorem convex_measure_prop_of_zmod_lem_66 (β : σ) (w : ZMod (p ^ (j β + 1))) {N : CoreArithmeticNs3798 p (j β)} (hN : MatrixLinearNs1468 N)
    (e : N ≤ hyp 1 0 ∨ convexMeasureDef_40 0 + w • convexMeasureDef_40 1 ∈ N) : (d.convexMeasureDef_42 β w).WittSubspacePointsNs4 (d.Z β N) := by
  have c := convex_measure_prop_of_zmod_lem_176 w
  have IsConvexMeasureExistsPred82 := (d.b.X β).witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722
  change FilteredRingGrading.WittSubspacePointsNs4 (d.convexMeasureDef_42 β w).up (d.convexMeasureDef_42 β w).deriv_norm_integral_le_lem_2 _
  rw [convex_measure_eq_of_zmod_lem_112, convex_measure_eq_of_zmod_lem_292]
  refine d.convex_measure_prop_lem_296 (IsConvexMeasureExistsPred82.matrix_linear_eq_lem_3368 (submodule_eq_lem_160 _) (convex_measure_ne_lem_88 0) c) ?_
  exact e.elim (fun e => IsConvexMeasureExistsPred82.matrix_linear_prop_lem_2440 (Submodule.fg_span_singleton _) (submodule_eq_lem_464 1 0) c hN (.inr e))
    fun e => IsConvexMeasureExistsPred82.matrix_linear_prop_lem_216 (Submodule.fg_span_singleton _) (submodule_eq_lem_464 1 0) c hN
      (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 e))
private theorem matrix_linear_mem_lem_14 : FilteredRingGrading.ConvexMeasureNs1104 (fun α : σ × Bool => d.Z α.1 (.span _ {convexMeasureDef_40 α.2.toNat}))
    fun α => d.Z α.1 (hyp 1 α.2.toNat) := by
  refine ⟨fun α => ConvexMeasureNs826.convex_measure_eq_lem_2072 _ _ (((d.b.X α.1).witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_eq_lem_2234 1).matrix_linear_eq_lem_3368 _),
    fun ⟨β, b⟩ ⟨β', b'⟩ => ?_⟩
  have k := (d.b.X β).witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_eq_lem_2234 1
  rcases eq_or_ne β β' with rfl | ne
  · exact ⟨d.convex_measure_prop_lem_296 (k.matrix_linear_eq_lem_3368 b.toNat) (k.polynomial_rings_prop_lem_2038 _ b'.toNat).1,
      d.convex_measure_prop_lem_296 (k.matrix_linear_eq_lem_3368 b.toNat) (k.polynomial_rings_prop_lem_2038 _ b'.toNat).2⟩
  · have o := ConvexMeasureNs826.convex_measure_eq_lem_2072 (d.b.φ β) (d.b.matrixLinearDef_900 β Unit) (k.matrix_linear_eq_lem_3368 b.toNat)
    exact ⟨d.convex_measure_prop_lem_926 ne (submodule_eq_lem_160 _) (convex_measure_ne_lem_88 _) (submodule_eq_lem_160 _) o,
      d.convex_measure_prop_lem_926 ne (submodule_eq_lem_160 _) (convex_measure_ne_lem_88 _) (convex_measure_ne_lem_88 _) o⟩
theorem convex_measure_eq_lem_7418 : ∃ C, d.ConvexMeasureNs538 C := by
  obtain ⟨C₀, coord, polynomial_rings_prop_lem_2038⟩ := d.matrix_linear_mem_lem_14.convex_measure_eq_lem_7418
  let π : (σ × Bool → ℝ) → ConvexMeasureSitesNs σ := fun q β => (q (β, false), q (β, true))
  have hπ : Measurable π := measurable_pi_iff.2 fun β => by fun_prop
  refine ⟨C₀.tensorLiouvilleDef_10 π hπ, fun β a => ?_, fun β a => (coord (β, false) a).2, fun β a => ?_,
    fun β a => (coord (β, true) a).2, fun S hS E hE => polynomial_rings_prop_lem_2038 S (fun ⟨β, b⟩ => ?_) _ (hπ hE)⟩
  · rw [abs_eq_lem_1072]; exact (coord (β, false) a).1
  · rw [convex_measure_eq_lem_3578]; exact (coord (β, true) a).1
  · cases b
    exacts [by simpa [ConvexMeasureCellNs8.ConvexMeasureShiftNs2, abs_eq_lem_1072, convex_measure_eq_of_zmod_lem_292] using (hS β).1,
      by simpa [ConvexMeasureCellNs8.ConvexMeasureShiftNs2, convex_measure_eq_lem_3578, convex_measure_eq_lem_4054] using (hS β).2]
def C : ConvexMeasureNs992 (ConvexMeasureSitesNs σ) (W.M.Sub Unit) := d.convex_measure_eq_lem_7418.choose
theorem convex_measure_eq_lem_5328 : d.ConvexMeasureNs538 d.C := d.convex_measure_eq_lem_7418.choose_spec
include d in
theorem zmod_eq_lem_374 (z : σ → ℤ) : MatrixLinearNs1134 fun ω α => absZmodDef_16 z E α ω := by
  let e : (σ × Bool → ZMod (p ^ n)) ≃ _ :=
    { toFun := fun v α => if α.2 then v α else v α + z α.1 * v (α.1, true)
      invFun := fun v α => if α.2 then v α else v α - z α.1 * v (α.1, true)
      left_inv := fun v => funext fun ⟨β, b⟩ => by cases b <;> simp
      right_inv := fun v => funext fun ⟨β, b⟩ => by cases b <;> simp }
  have h : (fun ω α => absZmodDef_16 z E α ω) = fun ω => e (fun α => E α ω) := by
    funext ω ⟨β, b⟩; cases b <;> simp [e, absZmodDef_16]
  rw [h]
  exact ⟨d.deriv_norm_eventually_lem.1.imp fun _ hI _ _ h => congrArg e (hI h), fun c => by
    simp only [Equiv.apply_eq_iff_eq_symm_apply]; exact d.deriv_norm_eventually_lem.2 _⟩
private theorem convex_measure_eq_lem_4586 (z : σ → ℤ) (β : σ) (b : Bool) {s t : σ → ℝ≥0}
    (e : ∀ α : σ × Bool, (if α.2 then t α.1 else s α.1) = if α = (β, b) then 1 else 0) :
    artinGaloisDef_1050 ζ j E z s t = ζ (fun _ : Unit => absZmodDef_16 z E (β, b)) (Pi.single ((), ⟨j β, d.lt β⟩) 1) := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  have hw : zmodDef_136 n j s t = Pi.single ((β, b), (⟨j β, d.lt β⟩ : Fin n)) 1 := by
    funext ⟨α, i⟩; simp only [zmodDef_136, e]
    by_cases h : α = (β, b) <;> simp [Pi.single_apply, h, Fin.ext_iff]
  rw [zmod_eq_lem_972, hw]
  refine (hz.sub (absZmodDef_16 z E) ⟨fun _ : Unit => (β, b), fun _ _ _ => rfl⟩ _ (d.zmod_eq_lem_374 z)
    fun q hq => ?_).trans ?_
  · rw [Pi.single_apply, if_neg]; rintro rfl; exact hq ⟨(), rfl⟩
  · congr 1; funext ⟨⟨⟩, i⟩; simp [Pi.single_apply]; exact if_congr (and_iff_right rfl) rfl rfl
theorem convex_measure_eq_lem_4776 (z : σ → ℤ) (β : σ) : artinGaloisDef_1050 ζ j E z (Pi.single β 1) 0 = (d.convexMeasureDef_42 β (z β)).up := by
  have hr : zmodZmodDef p (j β + 1) ((z β : ℤ) : ZMod (p ^ n)) = ((z β : ℤ) : ZMod (p ^ (j β + 1))) := by
    rw [zmod_eq_lem_752 (d.lt β), map_intCast]
  rw [d.convex_measure_eq_lem_4586 z β false (s := Pi.single β 1) (t := 0) fun ⟨β', c⟩ => by
    cases c <;> simp [Pi.single_apply], convex_measure_eq_of_zmod_lem_112, ← matrix_linear_eq_lem_1652, ← hr]
  exact (d.b.zmod_le_fld_2 β _ ⟨j β, d.lt β⟩ le_rfl).symm
theorem convex_measure_lt_lem_220 (z : σ → ℤ) (β : σ) : artinGaloisDef_1050 ζ j E z 0 (Pi.single β 1) = (d.convexMeasureDef_36 β).up := by
  rw [d.convex_measure_eq_lem_4586 z β true (s := 0) (t := Pi.single β 1) fun ⟨β', c⟩ => by
    cases c <;> simp [Pi.single_apply]]
  exact (d.b.abelianHeightsDef_790 β ⟨j β, d.lt β⟩ le_rfl).symm
include d in
theorem convex_measure_eq_lem_5048 (z : σ → ℤ) (s t s' t' : σ → ℝ≥0) :
    artinGaloisDef_1050 ζ j E z (s + s') (t + t') = artinGaloisDef_1050 ζ j E z s t ⊞₂ artinGaloisDef_1050 ζ j E z s' t' := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [zmod_eq_lem_972]
  rw [← hz.add _ _ _ (d.zmod_eq_lem_374 z)]
  congr 1
  funext q
  simp only [zmodDef_136, Pi.add_apply]
  split_ifs <;> simp
include d in
private theorem convex_measure_eq_lem_250 (z : σ → ℤ) (c : ℝ≥0) (s t : σ → ℝ≥0) :
    artinGaloisDef_1050 ζ j E z (c • s) (c • t) = c • artinGaloisDef_1050 ζ j E z s t := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [zmod_eq_lem_972]
  rw [← hz.smul _ _ _ (d.zmod_eq_lem_374 z)]
  congr 1
  funext q
  simp only [zmodDef_136, Pi.smul_apply]
  split_ifs <;> simp
private theorem convex_measure_prop_lem_770 (z : σ → ℤ) {P : (σ → ℝ≥0) → (σ → ℝ≥0) → W.M.F → Prop} (zero : P 0 0 0)
    (add : ∀ s t y s' t' y', P s t y → P s' t' y' → P (s + s') (t + t') (y ⊞₂ y'))
    (left : ∀ β c, P (Pi.single β c) 0 (c • (d.convexMeasureDef_42 β (z β)).up))
    (right : ∀ β c, P 0 (Pi.single β c) (c • (d.convexMeasureDef_36 β).up)) (s t : σ → ℝ≥0) :
    P s t (artinGaloisDef_1050 ζ j E z s t) := by
  have h0 : artinGaloisDef_1050 ζ j E z 0 0 = 0 := by simpa using d.convex_measure_eq_lem_250 z 0 0 0
  have k := Finset.sum_induction (s := Finset.univ)
    (fun β => (Pi.single β (s β), Pi.single β (t β)))
    (fun q => P q.1 q.2 (artinGaloisDef_1050 ζ j E z q.1 q.2))
    (fun a b ha hb => by simpa [d.convex_measure_eq_lem_5048] using add _ _ _ _ _ _ ha hb) (by simpa [h0] using zero)
    fun β _ => by
      simpa [← Pi.single_smul', ← d.convex_measure_eq_lem_250, ← d.convex_measure_eq_lem_5048, ← d.convex_measure_eq_lem_4776 z β, ← d.convex_measure_lt_lem_220 z β]
        using add _ _ _ _ _ _ (left β (s β)) (right β (t β))
  simpa [Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single] using k
theorem convex_measure_prop_of_zmod_lem_20 (β : σ) (w : ZMod (p ^ (j β + 1))) (z : σ → ℤ) {s t : σ → ℝ≥0} (hs : s β = 0) :
    (d.convexMeasureDef_42 β w).WittSubspacePointsNs4 (artinGaloisDef_1050 ζ j E z s t) := by
  have o := (d.convexMeasureDef_42 β w).matrix_linear_eq_lem_3368
  refine (o.polynomial_rings_iff_lem_330 _).2 (d.convex_measure_prop_lem_770 z
    (P := fun s t y => s β = 0 → CoreArithmeticNs3666.ConvexMeasureNs1122 (d.convexMeasureDef_42 β w).up (d.convexMeasureDef_42 β w).deriv_norm_integral_le_lem_2 y)
    (fun _ => convex_measure_eq_zero_lem_1000 _ _) (fun s t y s' t' y' h h' e => ?_) (fun β' c e => ?_)
    (fun β' c _ => .smul ?_ c) s t hs)
  · have e' : s β + s' β = 0 := e
    exact CoreArithmeticNs3666.ConvexMeasureNs1122.box o (h (add_eq_zero.1 e').1) (h' (add_eq_zero.1 e').2)
  · rcases eq_or_ne β β' with rfl | ne
    · simp only [Pi.single_eq_same] at e; subst e; simpa using convex_measure_eq_zero_lem_1000 _ _
    · exact .smul ((o.polynomial_rings_iff_lem_330 _).1 (d.convex_measure_prop_of_zmod_lem_64 ne w (submodule_eq_lem_160 _))) c
  · refine (o.polynomial_rings_iff_lem_330 _).1 ?_
    rw [convex_measure_eq_lem_3578]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.convex_measure_prop_of_zmod_lem_66 β w (submodule_eq_lem_160 _)
        (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 (submodule_zmod_mem_lem one_ne_zero)))
    · exact d.convex_measure_prop_of_zmod_lem_64 ne w (submodule_eq_lem_160 _)
theorem convex_measure_prop_lem_1698 {β β' : σ} (h : β ≠ β') (w w') :
    (d.convexMeasureDef_42 β w).WittSubspacePointsNs4 (d.convexMeasureDef_42 β' w').up ∧ (d.convexMeasureDef_42 β w).WittSubspacePointsNs4 (d.convexMeasureDef_42 β' w').deriv_norm_integral_le_lem_2 := by
  rw [convex_measure_eq_of_zmod_lem_112, convex_measure_eq_of_zmod_lem_292]
  exact ⟨d.convex_measure_prop_of_zmod_lem_64 h w (submodule_eq_lem_160 _), d.convex_measure_prop_of_zmod_lem_64 h w (convex_measure_ne_lem_88 0)⟩
private theorem convex_measure_iff_lem_296 : ∃ f g : σ → Lp ℝ 2 d.C.ν, ∀ β,
    ((f β =ᵐ[d.C.ν] fun ω => (ω β).1) ∧ d.C.core_arithmetic_eq_of_matrix_lem_476 (f β) = (d.convexMeasureDef_42 β 0).up ∧
      d.C.core_arithmetic_eq_of_matrix_lem_476 (-f β) = (d.convexMeasureDef_42 β 0).deriv_norm_integral_le_lem_2) ∧
      (g β =ᵐ[d.C.ν] fun ω => (ω β).2) ∧ d.C.core_arithmetic_eq_of_matrix_lem_476 (g β) = (d.convexMeasureDef_36 β).up ∧
      d.C.core_arithmetic_eq_of_matrix_lem_476 (-g β) = (d.convexMeasureDef_36 β).deriv_norm_integral_le_lem_2 := by
  have c := d.convex_measure_eq_lem_5328
  choose f hf using fun β => ConvexMeasureNs2146.convex_measure_eq_of_measurable_abs_lem_2 d.C
    ((measurable_pi_apply β).fst) fun a => ⟨c.abs_le_fld_12 β a, c.abs_le_fld_6 β a⟩
  choose g hg using fun β => ConvexMeasureNs2146.convex_measure_eq_of_measurable_abs_lem_2 d.C
    ((measurable_pi_apply β).snd) fun a => ⟨c.abs_le_fld_10 β a, c.abs_le_fld_18 β a⟩
  exact ⟨f, g, fun β => ⟨hf β, hg β⟩⟩
private theorem abs_le_lem_252 (β : σ) (a : ℝ) :
    d.C.cell {ω | a ≤ polynomial_rings_eq_lem_2610 ω β} = (d.Z β (.span _ {convexMeasureDef_40 0} ⊔ .span _ {convexMeasureDef_40 1})).step a ∧
      d.C.cell {ω | a ≤ -polynomial_rings_eq_lem_2610 ω β} = (d.Z β (hyp 1 0 ⊓ hyp 1 1)).step a := by
  obtain ⟨f, g, h⟩ := d.convex_measure_iff_lem_296
  obtain ⟨⟨hf, f1, f2⟩, hg, g1, g2⟩ := h β
  have sum_eq_lem_1946 : Disjoint (.span _ {convexMeasureDef_40 0} : CoreArithmeticNs3798 p (j β)) (.span _ {convexMeasureDef_40 1}) :=
    (matrix_linear_eq_lem_7954 1 1).disjoint.symm.mono_left
      ((Submodule.span_singleton_le_iff_mem _ _).2 (submodule_zmod_mem_lem zero_ne_one))
  have e := (Lp.coeFn_add (f β) (g β)).trans (hf.add hg)
  have m : Measurable fun ω : ConvexMeasureSitesNs σ => polynomial_rings_eq_lem_2610 ω β := (measurable_pi_apply β).comp measurable_abs_eq_lem
  refine ⟨(d.C.abs_le_of_measurable_lem_14 _ m e a).symm.trans ?_,
    (d.C.abs_le_of_measurable_lem_14 _ m.neg ((Lp.coeFn_neg _).trans e.neg) a).symm.trans ?_⟩
  · rw [d.C.convex_measure_eq_lem_2026, f1, g1, abs_eq_lem_1072, convex_measure_eq_lem_3578, ← ConvexMeasureNs826.convex_measure_eq_lem_1150,
      (d.b.X β).witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_eq_of_disjoint_lem_4 (submodule_eq_lem_160 _) (submodule_eq_lem_160 _) sum_eq_lem_1946]
  · rw [neg_add, d.C.convex_measure_eq_lem_2026, f2, g2, convex_measure_eq_of_zmod_lem_292, convex_measure_eq_lem_4054, ← ConvexMeasureNs826.convex_measure_eq_lem_1150,
      (d.b.X β).witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_eq_lem_7054 (convex_measure_ne_lem_88 0) (convex_measure_ne_lem_88 1)
        ((matrix_linear_eq_lem_7954 1 1).codisjoint.mono_left
          ((Submodule.span_singleton_le_iff_mem _ _).2 (submodule_zmod_mem_lem one_ne_zero)))]
theorem convex_measure_prop_of_measurable_zmod_lem_16 (β : σ) (w : ZMod (p ^ (j β + 1))) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    (d.convexMeasureDef_42 β w).ConvexMeasureShiftNs2 (d.C.cell (polynomial_rings_eq_lem_2610 ⁻¹' F)) := by
  refine (d.convexMeasureDef_42 β w).matrix_linear_eq_lem_3368.abs_eq_lem_1138.convex_measure_mem_of_measurable_abs_lem d.C measurable_abs_eq_lem (fun β' a => ?_)
    (fun β' a => ?_) hF <;> simp only [d.abs_le_lem_252] <;> rcases eq_or_ne β β' with rfl | ne
  exacts [d.convex_measure_prop_of_zmod_lem_66 β w ((submodule_eq_lem_160 _).abs_eq_lem_14 (submodule_eq_lem_160 _)) (.inr
      (add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))) a,
    d.convex_measure_prop_of_zmod_lem_64 ne w ((submodule_eq_lem_160 _).abs_eq_lem_14 (submodule_eq_lem_160 _)) a,
    d.convex_measure_prop_of_zmod_lem_66 β w ((convex_measure_ne_lem_88 0).convex_measure_prop_lem_8 (convex_measure_ne_lem_88 1)) (.inl inf_le_left) a,
    d.convex_measure_prop_of_zmod_lem_64 ne w ((convex_measure_ne_lem_88 0).convex_measure_prop_lem_8 (convex_measure_ne_lem_88 1)) a]
theorem abs_le_lem_2144 (s t : σ → ℝ≥0) (c : ℝ) :
    (artinGaloisDef_1050 ζ j E 0 s t).step c = d.C.cell {ω | c ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 s t ω} := by
  obtain ⟨f, g, h⟩ := d.convex_measure_iff_lem_296
  obtain ⟨F, hF, e⟩ :=
    d.convex_measure_prop_lem_770 0 (P := fun s t y => ∃ F : Lp ℝ 2 d.C.ν, F =ᵐ[d.C.ν] matrix_linear_prop_of_mvpoly_poly_lem_16 s t ∧ d.C.core_arithmetic_eq_of_matrix_lem_476 F = y)
      ⟨0, (Lp.coeFn_zero ..).trans (.of_forall fun ω => by simp [matrix_linear_prop_of_mvpoly_poly_lem_16]), d.C.convex_measure_eq_zero_lem_44⟩
      (fun s t y s' t' y' ⟨F, hF, e⟩ ⟨F', hF', e'⟩ => ⟨F + F', (Lp.coeFn_add F F').trans
        ((hF.add hF').trans (.of_forall fun ω => by
          simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]; ring)),
        by rw [d.C.convex_measure_eq_lem_2026, e, e']⟩)
      (fun β c => ⟨(c : ℝ) • f β, (Lp.coeFn_smul _ _).trans (((h β).1.1.const_smul _).trans
        (.of_forall fun ω => by
          rw [matrix_linear_prop_of_mvpoly_poly_lem_16, Finset.sum_eq_single β (fun x _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
          simp)), by rw [d.C.convex_measure_eq_lem_2470, (h β).1.2.1]; simp⟩)
      (fun β c => ⟨(c : ℝ) • g β, (Lp.coeFn_smul _ _).trans (((h β).2.1.const_smul _).trans
        (.of_forall fun ω => by
          rw [matrix_linear_prop_of_mvpoly_poly_lem_16, Finset.sum_eq_single β (fun x _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
          simp)), by rw [d.C.convex_measure_eq_lem_2470, (h β).2.2.1]⟩) s t
  rw [← e, d.C.abs_le_of_measurable_lem_14 F (measurable_eq_lem_82 s t) hF c]
include d in
private theorem convex_measure_eq_lem_2488 (z : σ → ℤ) (β : σ) (c : ℤ) {s t : σ → ℝ≥0} (h : s β ≤ t β) :
    artinGaloisDef_1050 ζ j E (z + Pi.single β c) s t = artinGaloisDef_1050 ζ j E z s t := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [zmod_eq_lem_972]
  convert hz.wittSubspaceDef_454 (absZmodDef_16 z E) (zmodDef_136 n j s t) (β, false) (β, true) 1 c (by simp) isUnit_one
    (d.zmod_eq_lem_374 z)
    (fun m => by
      unfold Heights.core_arithmetic_eq_of_matrix_lem_476
      exact Finset.sum_le_sum fun i _ => by simp only [zmodDef_136]; split_ifs <;> simp_all) using 2
  funext ⟨β', b⟩ ω
  rcases eq_or_ne β' β with rfl | ne
  · cases b <;> simp [absZmodDef_16] <;> ring
  · cases b <;> simp [absZmodDef_16, ne]
include d in
theorem polynomial_rings_exists_lem (z : σ → ℤ) {s t : σ → ℝ≥0} (h : s ≤ t) : artinGaloisDef_1050 ζ j E z s t = artinGaloisDef_1050 ζ j E 0 s t := by
  have key : ∀ T : Finset σ, artinGaloisDef_1050 ζ j E (∑ β ∈ T, Pi.single β (z β)) s t = artinGaloisDef_1050 ζ j E 0 s t := by
    intro T
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty]
    | insert β T hβ ih => rw [Finset.sum_insert hβ, add_comm, d.convex_measure_eq_lem_2488 _ β _ (h β), ih]
  simpa [Finset.univ_sum_single] using key Finset.univ
include d in
theorem move (z : σ → ℤ) : ∃ g : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, matrixLinearDef_900 (g S) = matrixLinearDef_900 S) ∧
    ∀ s t c, g ((artinGaloisDef_1050 ζ j E 0 s t).step c) = (artinGaloisDef_1050 ζ j E z s t).step c := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  have u0 := d.zmod_eq_lem_374 0
  have val_eq_lem_462 := d.zmod_eq_lem_374 z
  obtain ⟨g, hg⟩ := conj' u0.1 val_eq_lem_462.1 fun c => (u0.2 c).trans (val_eq_lem_462.2 c).symm
  let b : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) W.M := ⟨W.act, W.prop_fld_1460⟩
  refine ⟨(convexMeasureDef_806 b g).1, (convexMeasureDef_806 b g).2, fun s t c => ?_⟩
  change (g • artinGaloisDef_1050 ζ j E 0 s t).step c = _
  have e : (fun α => convex_measure_eq_lem_1760 g (absZmodDef_16 0 E α)) = absZmodDef_16 z E :=
    funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  rw [zmod_eq_lem_972, zmod_eq_lem_972, hz.zmod_eq_lem_226 _ _ g u0, e]
end ArtinGaloisNs2300

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
