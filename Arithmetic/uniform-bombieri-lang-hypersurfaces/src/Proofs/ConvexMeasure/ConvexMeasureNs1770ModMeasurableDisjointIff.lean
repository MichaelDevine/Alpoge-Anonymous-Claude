module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770CardNcardAbs
public import Proofs.ConvexMeasure.ConvexMeasureNs1770MeasurableEq82
import Proofs.MatrixLinear.MatrixLinearPolyNs4PolyMatrixLinear668
import Proofs.CoreArithmetic.ConvexMeasureNs2020ElementsCoreArithmeticLe
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ}

namespace CoreArithmeticNs1034
variable (X : CoreArithmeticNs1034 p Ω j κ)
theorem measurable_disjoint_iff_lem_2 : X.e Set.univ = 1 ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → X.e (E ∩ F) = X.e E * X.e F) ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → X.e (E ∪ F) = X.e E + X.e F) ∧
    (∀ E, MeasurableSet E → Sub.matrixLinearDef_58 (X.e E) ⊤ = X.C.cell E) ∧
    ∀ S, X.C.ConvexMeasureShiftNs2 S ↔ ∀ E, MeasurableSet E → Sub.matrixLinearDef_58 (X.e E) S ≤ S := (measurable_disjoint_iff_lem X.C).choose_spec
theorem convex_measure_le_lem_2610 (P : ConvexMeasureNs1122) : X.CoreArithmeticNs98 P ≤ X.M P :=
  X.C.convex_measure_le_of_measurable_lem_48 (P.measurable_eq_lem_112.diff P.measurable_abs_lt_lem) P.measurable_eq_lem_112 Set.sdiff_subset.eventuallyLE
abbrev CoreArithmeticNs1920 (P : ConvexMeasureNs1122) : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p) := Ω.sumDef_48 (X.CoreArithmeticNs98 P) (X.M P) (X.convex_measure_le_lem_2610 P)
abbrev mvpoly_poly_eq_lem_4 (P : ConvexMeasureNs1122) (S : Ω.Sub Unit) : (X.CoreArithmeticNs1920 P).Sub Unit := convexMeasureDef_906 (X.convex_measure_le_lem_2610 P) Unit S
def matrix_linear_eq_of_finrank_lem (P : ConvexMeasureNs1122) (D : ℕ) (ω : ConvexMeasureSitesNs B) (β : B) : ℤ := ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(ω β).1 * (p : ℝ) ^ D⌋

private theorem convex_measure_le_of_measurable_lem_16 {E F : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    X.C.cell E ≤ X.C.cell F := X.C.convex_measure_le_of_measurable_lem_48 hE hF h.eventuallyLE

private theorem convex_measure_eq_of_measurable_lem_84 {E F : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (X.C.cell F).matrixLinearDef_58 (X.e E) = X.C.cell (E ∩ F) := by
  rw [← X.measurable_disjoint_iff_lem_2.2.2.2.1 F hF, ← Sub.matrix_linear_eq_lem_2128, ← X.measurable_disjoint_iff_lem_2.2.1 E F hE hF, X.measurable_disjoint_iff_lem_2.2.2.2.1 _ (hE.inter hF)]

private def Stab (f : Ω.toCoreArithmeticNs170.matrixLinearDef_1282) (E : Set (ConvexMeasureSitesNs B)) : Prop :=
  MeasurableSet E ∧ (X.C.cell E).matrixLinearDef_58 f ≤ X.C.cell E

variable {X} in
private theorem Stab.convex_measure_eq_lem_2 {f : Ω.toCoreArithmeticNs170.matrixLinearDef_1282} {E F : Set (ConvexMeasureSitesNs B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∩ F) := by
  refine ⟨hE.1.inter hF.1, ?_⟩
  rw [X.C.measurable_eq_fld E F hE.1 hF.1]
  exact le_inf ((ConvexMeasureNs2020.core_arithmetic_le_lem_2282 f inf_le_left).trans hE.2) ((ConvexMeasureNs2020.core_arithmetic_le_lem_2282 f inf_le_right).trans hF.2)

variable {X} in
private theorem Stab.convex_measure_prop_of_measurable_lem {f : Ω.toCoreArithmeticNs170.matrixLinearDef_1282} {E F : Set (ConvexMeasureSitesNs B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∪ F) := by
  refine ⟨hE.1.union hF.1, ?_⟩
  rw [X.C.measurable_eq_fld_2 E F hE.1 hF.1]
  exact (Sub.submodule_eq_lem_330 f).l_sup.trans_le (sup_le_sup hE.2 hF.2)

private theorem convex_measure_mem_lem_70 {f : Ω.toCoreArithmeticNs170.matrixLinearDef_1282} {E : B → Set (ConvexMeasureSitesNs B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋂ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => simpa using ⟨MeasurableSet.univ, le_top.trans X.C.prop_fld_1436.ge⟩
  | insert β s _ ih => simpa only [Finset.set_biInter_insert] using (hE β).convex_measure_eq_lem_2 ih

private theorem convex_measure_mem_lem_272 {f : Ω.toCoreArithmeticNs170.matrixLinearDef_1282} {E : B → Set (ConvexMeasureSitesNs B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋃ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨MeasurableSet.empty, by rw [X.C.measurable_le_lem_26]; exact (Sub.submodule_eq_lem_330 f).l_bot.le⟩
  | insert β s _ ih => simpa only [Finset.set_biUnion_insert] using (hE β).convex_measure_prop_of_measurable_lem ih

private theorem convex_measure_prop_of_measurable_lem_10 {f : Ω.toCoreArithmeticNs170.matrixLinearDef_1282} {E : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E)
    (h : Commute f (X.e E)) : X.Stab f E := by
  refine ⟨hE, ?_⟩
  rw [← X.measurable_disjoint_iff_lem_2.2.2.2.1 E hE, ← Sub.matrix_linear_eq_lem_2128, h.eq]
  exact ConvexMeasureNs2020.core_arithmetic_iff_lem_656 _ _

omit [Fintype B] [DecidableEq B] in
private theorem measurable_eq_lem_188 (β : B) : Measurable fun ω : ConvexMeasureSitesNs B => (ω β).1 := (measurable_pi_apply β).fst
omit [Fintype B] [DecidableEq B] in
private theorem measurable_abs_le_lem_12 (β : B) : Measurable fun ω : ConvexMeasureSitesNs B => (ω β).2 := (measurable_pi_apply β).snd

private theorem convex_measure_mem_of_measurable_abs_lem_2 (P : ConvexMeasureNs1122) {f : Ω.toCoreArithmeticNs170.matrixLinearDef_1282}
    (core_arithmetic_eq_lem_15176 : ∀ F : Set (B → ℝ), MeasurableSet F → Commute f (X.e (polynomial_rings_eq_lem_2610 ⁻¹' F)))
    (hx : ∀ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).matrixLinearDef_58 f ≤ X.C.cell {ω | a ≤ (ω β).2}) :
    f ∈ matrixLinearDef_1238 (X.CoreArithmeticNs98 P) (X.M P) := by
  have schemesCurvesDef_666 : ∀ β (a : ℝ), X.Stab f {ω | a ≤ polynomial_rings_eq_lem_2610 ω β} := fun β a =>
    have hF : MeasurableSet {v : B → ℝ | a ≤ v β} := measurableSet_le measurable_const (measurable_pi_apply β)
    X.convex_measure_prop_of_measurable_lem_10 (measurable_abs_eq_lem hF) (core_arithmetic_eq_lem_15176 _ hF)
  have matrixLinearDef_1608 : ∀ β (a : ℝ), X.Stab f {ω | a ≤ (ω β).2} := fun β a =>
    ⟨measurableSet_le measurable_const (measurable_abs_le_lem_12 β), hx β a⟩
  have hM : X.Stab f P.CoreArithmeticNs918 := by
    convert X.convex_measure_mem_lem_70 (fun β => (schemesCurvesDef_666 β P.A).convex_measure_eq_lem_2 (matrixLinearDef_1608 β 0)) Finset.univ using 1
    ext ω
    simp [ConvexMeasureNs1122.CoreArithmeticNs918]
  have hK : X.Stab f (P.CoreArithmeticNs918 \ P.PolynomialRingsNs1660) := by
    convert hM.convex_measure_eq_lem_2 (X.convex_measure_mem_lem_272 (fun β => (schemesCurvesDef_666 β (P.A + P.Δ)).convex_measure_prop_of_measurable_lem (matrixLinearDef_1608 β P.R)) Finset.univ) using 1
    ext ω
    simp only [ConvexMeasureNs1122.CoreArithmeticNs918, ConvexMeasureNs1122.PolynomialRingsNs1660, ConvexMeasureNs1122.IsAbsLePred50, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_univ,
      Set.iUnion_true, Set.mem_iUnion, Set.mem_union]
    refine and_congr_right fun h => ⟨fun h' => ?_, fun ⟨β, hβ⟩ h' => ?_⟩
    · by_contra ne
      simp only [not_exists, not_or, not_le] at ne
      exact h' ⟨fun β => ⟨(h β).1, (ne β).1⟩, fun β => ⟨(h β).2, (ne β).2⟩⟩
    · exact hβ.elim (h'.1 β).2.not_ge (h'.2 β).2.not_ge
  exact ⟨hM.2, hK.2⟩

private theorem poly_mem_lem_46 (P : ConvexMeasureNs1122) {E : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E) : X.e E ∈ matrixLinearDef_1238 (X.CoreArithmeticNs98 P) (X.M P) :=
  ⟨(X.measurable_disjoint_iff_lem_2.2.2.2.2 _).1 (X.C.measurable_iff_lem_8 P.measurable_eq_lem_112) E hE,
    (X.measurable_disjoint_iff_lem_2.2.2.2.2 _).1 (X.C.measurable_iff_lem_8 (P.measurable_eq_lem_112.diff P.measurable_abs_lt_lem)) E hE⟩

private theorem convex_measure_le_of_measurable_lem_54 (P : ConvexMeasureNs1122) {E F : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.PolynomialRingsNs1660 ⊆ F) : X.mvpoly_poly_eq_lem_4 P (X.C.cell E) ≤ X.mvpoly_poly_eq_lem_4 P (X.C.cell F) := by
  have hM : MeasurableSet (P.CoreArithmeticNs918 : Set (ConvexMeasureSitesNs B)) := P.measurable_eq_lem_112
  have hK := hM.diff P.measurable_abs_lt_lem
  rw [MatrixLinearPolyNs4.matrix_linear_iff_lem_606, M, CoreArithmeticNs98, ← X.C.measurable_eq_fld _ _ hE hM, ← X.C.measurable_eq_fld _ _ hF hM,
    ← X.C.measurable_eq_fld_2 _ _ (hF.inter hM) hK]
  refine X.convex_measure_le_of_measurable_lem_16 (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.PolynomialRingsNs1660
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

private def measurableDef_2 (P : ConvexMeasureNs1122) (E : Set (ConvexMeasureSitesNs B)) : (X.CoreArithmeticNs1920 P).toCoreArithmeticNs170.matrixLinearDef_1282 := MatrixLinearPolyNs4.arithmeticAction (X.convex_measure_le_lem_2610 P) (X.e E)

private theorem convex_measure_eq_of_measurable_lem_66 (P : ConvexMeasureNs1122) {E : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E) :
    Sub.matrixLinearDef_58 (X.measurableDef_2 P E) ⊤ = X.mvpoly_poly_eq_lem_4 P (X.C.cell E) := by
  have hM : MeasurableSet (P.CoreArithmeticNs918 : Set (ConvexMeasureSitesNs B)) := P.measurable_eq_lem_112
  have cut : (X.M P).matrixLinearDef_58 (X.e E) = X.C.cell (E ∩ P.CoreArithmeticNs918) := X.convex_measure_eq_of_measurable_lem_84 hE hM
  rw [← MatrixLinearPolyNs4.matrix_linear_eq_lem_10688 (X.convex_measure_le_lem_2610 P), measurableDef_2, MatrixLinearPolyNs4.matrix_linear_eq_lem_13390 (X.poly_mem_lem_46 P hE) le_rfl, cut]
  exact le_antisymm (X.convex_measure_le_of_measurable_lem_54 P (hE.inter hM) hE fun ω hω => hω.1.1)
    (X.convex_measure_le_of_measurable_lem_54 P hE (hE.inter hM) fun ω hω => ⟨hω.1, fun β => ⟨(hω.2.1 β).1, (hω.2.2 β).1⟩⟩)

private theorem measurable_eq_zero_lem_10 (P : ConvexMeasureNs1122) {E : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E) (h : E ∩ P.PolynomialRingsNs1660 ⊆ ∅) : X.measurableDef_2 P E = 0 := by
  rw [← ConvexMeasureNs2020.core_arithmetic_iff_lem_976, X.convex_measure_eq_of_measurable_lem_66 P hE, ← le_bot_iff, ← convex_measure_eq_lem_3434 (X.convex_measure_le_lem_2610 P) Unit, ← X.C.measurable_le_lem_26]
  exact X.convex_measure_le_of_measurable_lem_54 P hE .empty h

private theorem convex_measure_eq_of_measurable_lem_140 (P : ConvexMeasureNs1122) {E F : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    X.measurableDef_2 P (E ∩ F) = X.measurableDef_2 P E * X.measurableDef_2 P F := by
  rw [measurableDef_2, X.measurable_disjoint_iff_lem_2.2.1 E F hE hF, MatrixLinearPolyNs4.core_arithmetic_eq_lem_24950 (X.poly_mem_lem_46 P hE) (X.poly_mem_lem_46 P hF), measurableDef_2, measurableDef_2]

private theorem convex_measure_eq_of_measurable_disjoint_lem_2 (P : ConvexMeasureNs1122) {E F : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : X.measurableDef_2 P (E ∪ F) = X.measurableDef_2 P E + X.measurableDef_2 P F := by
  rw [measurableDef_2, X.measurable_disjoint_iff_lem_2.2.2.1 E F hE hF h, MatrixLinearPolyNs4.matrix_eq_zero_lem_80 (X.poly_mem_lem_46 P hE) (X.poly_mem_lem_46 P hF), measurableDef_2, measurableDef_2]

private theorem convex_measure_eq_of_measurable_lem_136 (P : ConvexMeasureNs1122) {E F : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.PolynomialRingsNs1660 = F ∩ P.PolynomialRingsNs1660) : X.measurableDef_2 P E = X.measurableDef_2 P F := by
  have hR : MeasurableSet (P.PolynomialRingsNs1660 : Set (ConvexMeasureSitesNs B)) := P.measurable_abs_lt_lem
  have cut : ∀ E, MeasurableSet E → X.measurableDef_2 P E = X.measurableDef_2 P (E ∩ P.PolynomialRingsNs1660) := fun E hE => by
    conv_lhs => rw [← Set.inter_union_sdiff E P.PolynomialRingsNs1660]
    rw [X.convex_measure_eq_of_measurable_disjoint_lem_2 P (hE.inter hR) (hE.diff hR) (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right),
      X.measurable_eq_zero_lem_10 P (hE.diff hR) fun ω hω => hω.1.2 hω.2, add_zero]
  rw [cut E hE, cut F hF, h]

variable (p) in
private def convex_measure_eq_lem_120 (P : ConvexMeasureNs1122) (D : ℕ) (H : Set (B → ℕ)) : Set (ConvexMeasureSitesNs B) := {ω | ∃ h ∈ H, ∀ β, matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_eq_lem_162 (D : ℕ) (k : B → ℤ) : MeasurableSet (polynomial_rings_prop_lem_952 (p := p) D k) := by
  have m : Measurable fun (ω : ConvexMeasureSitesNs B) β => ⌊(ω β).1 * (p : ℝ) ^ D⌋ :=
    Measurable.of_eval fun β => ((measurable_eq_lem_188 β).mul_const _).floor
  exact m (MeasurableSet.of_discrete (s := {k' | ∀ β, k' β = k β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_eq_lem_144 (P : ConvexMeasureNs1122) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (convex_measure_eq_lem_120 p P D H) := by
  have m : Measurable (matrix_linear_eq_of_finrank_lem (p := p) P D : ConvexMeasureSitesNs B → B → ℤ) :=
    Measurable.of_eval fun β => ((measurable_eq_lem_188 β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p) in
private def core_arithmetic_eq_of_matrix_lem_476 (P : ConvexMeasureNs1122) (D : ℕ) (h : B → ℕ) : B → ℤ := fun β => ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - h β

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem prime_eq_lem_268 (P : ConvexMeasureNs1122) (D : ℕ) (h : B → ℕ) : convex_measure_eq_lem_120 p P D {h} = polynomial_rings_prop_lem_952 (p := p) D (core_arithmetic_eq_of_matrix_lem_476 p P D h) := by
  ext ω
  simp only [convex_measure_eq_lem_120, polynomial_rings_prop_lem_952, core_arithmetic_eq_of_matrix_lem_476, matrix_linear_eq_of_finrank_lem, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  exact forall_congr' fun β => by omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem convex_measure_eq_lem_3368 (P : ConvexMeasureNs1122) (D : ℕ) (H H' : Set (B → ℕ)) :
    convex_measure_eq_lem_120 p P D (H ∪ H') = convex_measure_eq_lem_120 p P D H ∪ convex_measure_eq_lem_120 p P D H' := by
  ext ω
  simp only [convex_measure_eq_lem_120, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem disjoint_prop_lem_26 (P : ConvexMeasureNs1122) (D : ℕ) {H H' : Set (B → ℕ)} (h : Disjoint H H') :
    Disjoint (convex_measure_eq_lem_120 p P D H) (convex_measure_eq_lem_120 p P D H') := by
  rw [Set.disjoint_left]
  rintro ω ⟨a, ha, matrix_linear_eq_lem_13958⟩ ⟨b, hb, artin_galois_le_lem_2990⟩
  obtain rfl : a = b := funext fun β => Nat.cast_injective (R := ℤ) ((matrix_linear_eq_lem_13958 β).symm.trans (artin_galois_le_lem_2990 β))
  exact Set.disjoint_left.1 h ha hb

variable (p B) in
private def box (P : ConvexMeasureNs1122) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem convex_measure_le_lem_2276 (P : ConvexMeasureNs1122) (D : ℕ) {ω : ConvexMeasureSitesNs B} (hω : ω ∈ P.PolynomialRingsNs1660) : ω ∈ convex_measure_eq_lem_120 p P D (box B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have polynomial_rings_prop_of_finrank_lem : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have core_arithmetic_eq_lem_15176 := hω.1 β
    have hx := hω.2 β
    simp only [polynomial_rings_eq_lem_2610] at core_arithmetic_eq_lem_15176
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [core_arithmetic_eq_lem_15176.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [core_arithmetic_eq_lem_15176.2, hx.1]) hq)⟩
  refine ⟨fun β => (matrix_linear_eq_of_finrank_lem (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_), fun β => ?_⟩
  · have := polynomial_rings_prop_of_finrank_lem β
    rw [Finset.mem_range, matrix_linear_eq_of_finrank_lem]
    omega
  · have := polynomial_rings_prop_of_finrank_lem β
    simp only [matrix_linear_eq_of_finrank_lem]
    omega

omit [Fact p.Prime] in
private theorem convex_measure_eq_lem_166 (P : ConvexMeasureNs1122) (D : ℕ) (H : Set (B → ℕ)) :
    convex_measure_eq_lem_120 p P D (H ∩ box B p P D) ∩ P.PolynomialRingsNs1660 = convex_measure_eq_lem_120 p P D H ∩ P.PolynomialRingsNs1660 := by
  refine Set.Subset.antisymm (fun ω ⟨⟨h, hh, e⟩, hω⟩ => ⟨⟨h, hh.1, e⟩, hω⟩) fun ω ⟨⟨h, hh, e⟩, hω⟩ => ?_
  obtain ⟨h', hh', e'⟩ := convex_measure_le_lem_2276 (p := p) P D hω
  obtain rfl : h = h' := funext fun β => Nat.cast_injective (R := ℤ) ((e β).symm.trans (e' β))
  exact ⟨⟨h, ⟨hh, hh'⟩, e⟩, hω⟩

private theorem sum_mem_lem_2124 (P : ConvexMeasureNs1122) (D : ℕ) (s : Finset (B → ℕ)) :
    ∑ h ∈ s, X.measurableDef_2 P (convex_measure_eq_lem_120 p P D {h}) = X.measurableDef_2 P (convex_measure_eq_lem_120 p P D s) := by
  induction s using Finset.induction_on with
  | empty => exact (X.measurable_eq_zero_lem_10 P (measurable_eq_lem_144 P D _) fun ω ⟨⟨h, hh, _⟩, _⟩ => by simp at hh).symm
  | insert h s hs ih =>
    rw [Finset.sum_insert hs, ih, Finset.coe_insert, Set.insert_eq, convex_measure_eq_lem_3368, X.convex_measure_eq_of_measurable_disjoint_lem_2 P
      (measurable_eq_lem_144 P D _) (measurable_eq_lem_144 P D _) (disjoint_prop_lem_26 P D (Set.disjoint_singleton_left.2 hs))]

private theorem convex_measure_mem_lem_286 (P : ConvexMeasureNs1122) (D : ℕ) (h : B → ℕ) (ne : X.measurableDef_2 P (convex_measure_eq_lem_120 p P D {h}) ≠ 0) :
    h ∈ box B p P D := by
  by_contra hh
  refine ne (X.measurable_eq_zero_lem_10 P (measurable_eq_lem_144 P D _) ?_)
  rw [← convex_measure_eq_lem_166]
  rintro ω ⟨⟨h', ⟨rfl, hb⟩, -⟩, -⟩
  exact hh hb

private def convexMeasureDef_460 (P : ConvexMeasureNs1122) (D : ℕ) : (B → ℕ) →₀ (X.CoreArithmeticNs1920 P).toCoreArithmeticNs170.matrixLinearDef_1282 :=
  Finsupp.onFinset (box B p P D) (fun h => X.measurableDef_2 P (convex_measure_eq_lem_120 p P D {h})) (X.convex_measure_mem_lem_286 P D)

private theorem convex_measure_eq_lem_7184 (P : ConvexMeasureNs1122) (D : ℕ) : (X.convexMeasureDef_460 P D).sum (fun _ f => f) = 1 := by
  rw [convexMeasureDef_460, Finsupp.onFinset_sum _ fun _ => rfl, sum_mem_lem_2124,
    X.convex_measure_eq_of_measurable_lem_136 P (measurable_eq_lem_144 P D _) .univ, measurableDef_2, X.measurable_disjoint_iff_lem_2.1, MatrixLinearPolyNs4.core_arithmetic_eq_lem_248]
  rw [Set.univ_inter, Set.inter_eq_right]
  exact fun ω => convex_measure_le_lem_2276 P D

private def convexMeasureDef_422 (P : ConvexMeasureNs1122) (D : ℕ) : MatrixLinearNs1280 (X.CoreArithmeticNs1920 P) (B → ℕ) where
  π := X.convexMeasureDef_460 P D
  idem h := (X.convex_measure_eq_of_measurable_lem_140 P (measurable_eq_lem_144 P D _) (measurable_eq_lem_144 P D _)).symm.trans (by rw [Set.inter_self]; rfl)
  matrix_linear_eq_zero_lem_1342 h h' ne := (X.convex_measure_eq_of_measurable_lem_140 P (measurable_eq_lem_144 P D _) (measurable_eq_lem_144 P D _)).symm.trans (by
    rw [(disjoint_prop_lem_26 P D (Set.disjoint_singleton.2 ne)).inter_eq]
    exact X.measurable_eq_zero_lem_10 P .empty Set.inter_subset_left)
  total := X.convex_measure_eq_lem_7184 P D

private theorem convex_measure_eq_lem_1722 (P : ConvexMeasureNs1122) (D : ℕ) (h : B → ℕ) :
    (X.convexMeasureDef_422 P D).π h = MatrixLinearPolyNs4.arithmeticAction (X.convex_measure_le_lem_2610 P) (X.e (polynomial_rings_prop_lem_952 (p := p) D (core_arithmetic_eq_of_matrix_lem_476 p P D h))) := by
  rw [← prime_eq_lem_268]
  rfl

private theorem convex_measure_eq_lem_3610 (P : ConvexMeasureNs1122) (D : ℕ) (H : Set (B → ℕ)) :
    (X.convexMeasureDef_422 P D).core_arithmetic_prop_lem_12 H = X.mvpoly_poly_eq_lem_4 P (X.C.cell (convex_measure_eq_lem_120 p P D H)) := by
  classical
  have pr : (X.convexMeasureDef_422 P D).card_abs_prod_le_lem H = X.measurableDef_2 P (convex_measure_eq_lem_120 p P D H) := by
    change (X.convexMeasureDef_460 P D).sum _ = _
    rw [convexMeasureDef_460, Finsupp.onFinset_sum _ fun _ => by simp, ← Finset.sum_filter, sum_mem_lem_2124]
    refine X.convex_measure_eq_of_measurable_lem_136 P (measurable_eq_lem_144 P D _) (measurable_eq_lem_144 P D _) ?_
    rw [← convex_measure_eq_lem_166 P D H, Finset.coe_filter, Set.inter_comm H]
    rfl
  rw [MatrixLinearNs1280.core_arithmetic_prop_lem_12, pr, X.convex_measure_eq_of_measurable_lem_66 P (measurable_eq_lem_144 P D H)]

private theorem artin_galois_exists_of_card_lem (P : ConvexMeasureNs1122) {D : ℕ} {F : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p) → Ω.toCoreArithmeticNs170.matrixLinearDef_1282} (hF : X.IsSuppExistsPred D F)
    (keep : ∀ ξ, F ξ ∈ matrixLinearDef_1238 (X.CoreArithmeticNs98 P) (X.M P)) :
    ∃ co : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ (X.CoreArithmeticNs1920 P).toCoreArithmeticNs170.matrixLinearDef_1282, (∀ ξ, MatrixLinearPolyNs4.arithmeticAction (X.convex_measure_le_lem_2610 P) (F ξ) = coreArithmeticDef_584 co ξ) ∧
      ∀ I h h', (X.convexMeasureDef_422 P D).π h' * co I * (X.convexMeasureDef_422 P D).π h ≠ 0 →
        ∀ β, h' β * p ^ j β = h β * p ^ j β + WittSubspaceNs1048.absDef_436 p I β := by
  refine MatrixLinearPolyNs4.witt_poly_coeff_eq_lem_2 (X.convexMeasureDef_422 P D) _ (fun I h h' => ∀ β, h' β * p ^ j β = h β * p ^ j β + WittSubspaceNs1048.absDef_436 p I β)
    fun h h' => ?_
  obtain ⟨co, supp, val⟩ := hF (core_arithmetic_eq_of_matrix_lem_476 p P D h) (core_arithmetic_eq_of_matrix_lem_476 p P D h')
  have m := X.poly_mem_lem_46 P (measurable_eq_lem_162 (p := p) D (core_arithmetic_eq_of_matrix_lem_476 p P D h))
  have m' := X.poly_mem_lem_46 P (measurable_eq_lem_162 (p := p) D (core_arithmetic_eq_of_matrix_lem_476 p P D h'))
  have mem : ∀ I, co I ∈ matrixLinearDef_1238 (X.CoreArithmeticNs98 P) (X.M P) :=
    MatrixLinearPolyNs4.witt_subspace_mem_of_submodule_lem (p := p) co (Subalgebra.toSubmodule _) fun ξ =>
      (Subalgebra.mem_toSubmodule _).2 (val ξ ▸ mul_mem (mul_mem m' (keep ξ)) m)
  refine ⟨co.mapRange _ MatrixLinearPolyNs4.matrix_eq_zero_lem_84, fun I hI β => ?_, fun ξ => ?_⟩
  · have := supp I (Finsupp.support_mapRange hI) β
    simp only [core_arithmetic_eq_of_matrix_lem_476] at this
    zify
    linear_combination -this
  · rw [MatrixLinearPolyNs4.matrix_linear_eq_lem_492 _ co mem, ← val, MatrixLinearPolyNs4.core_arithmetic_eq_lem_24950 (mul_mem m' (keep ξ)) m, MatrixLinearPolyNs4.core_arithmetic_eq_lem_24950 m' (keep ξ), convex_measure_eq_lem_1722, convex_measure_eq_lem_1722]

private theorem convex_measure_prop_of_abs_lem_16 {D c : ℕ} {f : Ω.toCoreArithmeticNs170.matrixLinearDef_1282} {β : B} (hf : ∀ a : ℝ,
      (X.C.cell {ω | a ≤ (ω β).1}).matrixLinearDef_58 f ≤ X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1})
    {k k' : B → ℤ} (h : k' β + c < k β) : X.e (polynomial_rings_prop_lem_952 (p := p) D k') * f * X.e (polynomial_rings_prop_lem_952 (p := p) D k) = 0 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have m : ∀ a : ℝ, MeasurableSet {ω : ConvexMeasureSitesNs B | a ≤ (ω β).1} := fun a =>
    measurableSet_le measurable_const (measurable_eq_lem_188 β)
  have up : X.C.cell (polynomial_rings_prop_lem_952 (p := p) D k) ≤ X.C.cell {ω | k β / (p : ℝ) ^ D ≤ (ω β).1} :=
    X.convex_measure_le_of_measurable_lem_16 (measurable_eq_lem_162 D k) (m _) fun ω hω => (div_le_iff₀ hq).2 (hω β ▸ Int.floor_le _)
  rw [← ConvexMeasureNs2020.core_arithmetic_iff_lem_976, Sub.matrix_linear_eq_lem_2128, Sub.matrix_linear_eq_lem_2128, X.measurable_disjoint_iff_lem_2.2.2.2.1 _ (measurable_eq_lem_162 D k),
    ← le_bot_iff]
  refine (ConvexMeasureNs2020.core_arithmetic_le_lem_2282 _ ((ConvexMeasureNs2020.core_arithmetic_le_lem_2282 f up).trans (hf _))).trans ?_
  rw [X.convex_measure_eq_of_measurable_lem_84 (measurable_eq_lem_162 D k') (m _), ← X.C.measurable_le_lem_26]
  refine X.convex_measure_le_of_measurable_lem_16 ((measurable_eq_lem_162 D k').inter (m _)) .empty fun ω hω => ?_
  have low : k β / (p : ℝ) ^ D - c / (p : ℝ) ^ D ≤ (ω β).1 := hω.2
  rw [← sub_div, div_le_iff₀ hq] at low
  have : k β - c ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ := Int.le_floor.2 (by exact_mod_cast low)
  rw [hω.1 β] at this
  omega
end CoreArithmeticNs1034

namespace ConvexMeasureModNs2
variable {X : CoreArithmeticNs1034 p Ω j κ} {D c : ℕ} (u : ConvexMeasureModNs2 X D c) (P : ConvexMeasureNs1122)
private theorem convex_measure_mem_lem_134 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) : (u.U ξ).1 ∈ matrixLinearDef_1238 (X.CoreArithmeticNs98 P) (X.M P) :=
  X.convex_measure_mem_of_measurable_abs_lem_2 P (u.measurable_fld_2 ξ) fun β a => (u.abs_le_fld_8 ξ β a).le

private theorem convex_measure_mem_lem_6 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) : (u.U ξ)⁻¹.1 ∈ matrixLinearDef_1238 (X.CoreArithmeticNs98 P) (X.M P) :=
  X.convex_measure_mem_of_measurable_abs_lem_2 P (fun F hF => (u.measurable_fld_2 ξ F hF).units_inv_left) fun β a => by
    conv_lhs => rw [← u.abs_le_fld_8 ξ β a]
    rw [← Sub.matrix_linear_eq_lem_2128, Units.inv_mul, Sub.matrix_linear_eq_lem_11784]

private def IsConvexMeasureEqZeroPred10 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) : (X.CoreArithmeticNs1920 P).toCoreArithmeticNs170.matrixLinearDef_1282ˣ := MatrixLinearPolyNs4.matrixLinearDef_358 (u.U ξ) (u.convex_measure_mem_lem_134 P ξ) (u.convex_measure_mem_lem_6 P ξ)

private theorem convex_measure_eq_zero_lem_118 (ξ ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) (h h' : B → ℕ) (β : B) (hh : h β + (c + 1) < h' β) :
    (X.convexMeasureDef_422 P D).π h' * ((u.IsConvexMeasureEqZeroPred10 P ε)⁻¹ * (u.IsConvexMeasureEqZeroPred10 P ξ)⁻¹ * u.IsConvexMeasureEqZeroPred10 P (ξ + ε)).1 * (X.convexMeasureDef_422 P D).π h = 0 := by
  have m := fun h => X.poly_mem_lem_46 P (CoreArithmeticNs1034.measurable_eq_lem_162 (p := p) D (CoreArithmeticNs1034.core_arithmetic_eq_of_matrix_lem_476 p P D h))
  have polynomial_rings_eq_lem := mul_mem (u.convex_measure_mem_lem_6 P ε) (u.convex_measure_mem_lem_6 P ξ)
  have polynomial_rings_eq_of_matrix_lem_166 := mul_mem polynomial_rings_eq_lem (u.convex_measure_mem_lem_134 P (ξ + ε))
  have eq : ((u.IsConvexMeasureEqZeroPred10 P ε)⁻¹ * (u.IsConvexMeasureEqZeroPred10 P ξ)⁻¹ * u.IsConvexMeasureEqZeroPred10 P (ξ + ε)).1 =
      MatrixLinearPolyNs4.arithmeticAction (X.convex_measure_le_lem_2610 P) ((u.U ε)⁻¹.1 * (u.U ξ)⁻¹.1 * (u.U (ξ + ε)).1) := by
    rw [MatrixLinearPolyNs4.core_arithmetic_eq_lem_24950 polynomial_rings_eq_lem (u.convex_measure_mem_lem_134 P _), MatrixLinearPolyNs4.core_arithmetic_eq_lem_24950 (u.convex_measure_mem_lem_6 P ε) (u.convex_measure_mem_lem_6 P ξ)]
    rfl
  rw [eq, CoreArithmeticNs1034.convex_measure_eq_lem_1722, CoreArithmeticNs1034.convex_measure_eq_lem_1722, ← MatrixLinearPolyNs4.core_arithmetic_eq_lem_24950 (m h') polynomial_rings_eq_of_matrix_lem_166, ← MatrixLinearPolyNs4.core_arithmetic_eq_lem_24950 (mul_mem (m h') polynomial_rings_eq_of_matrix_lem_166) (m h),
    ← Units.val_mul, ← Units.val_mul, X.convex_measure_prop_of_abs_lem_16 (u.IsAbsPropPred42 ξ ε β) (by simp only [CoreArithmeticNs1034.core_arithmetic_eq_of_matrix_lem_476]; omega), MatrixLinearPolyNs4.matrix_eq_zero_lem_84]
end ConvexMeasureModNs2

theorem tensor_liouville_eq_lem_190 {X : CoreArithmeticNs1034 p Ω j κ} {D c : ℕ} (u : ConvexMeasureModNs2 X D c) (P : ConvexMeasureNs1122) :
    ∃ w : CoreArithmeticNs106 (X.CoreArithmeticNs1920 P) j (c + 1),
      (∀ H : Set (B → ℕ), w.G.core_arithmetic_prop_lem_12 H = X.mvpoly_poly_eq_lem_4 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β})) ∧
      ∀ ξ S, S ≤ X.M P → (X.mvpoly_poly_eq_lem_4 P S).matrixLinearDef_58 (w.U ξ).1 = X.mvpoly_poly_eq_lem_4 P (S.matrixLinearDef_58 (u.U ξ).1) := by
  obtain ⟨co, val, hom⟩ := X.artin_galois_exists_of_card_lem P u.poly (u.convex_measure_mem_lem_134 P)
  obtain ⟨artin_galois_eq_zero_lem_818, val', hom'⟩ := X.artin_galois_exists_of_card_lem P u.prop_fld_1458 (u.convex_measure_mem_lem_6 P)
  have zero : u.IsConvexMeasureEqZeroPred10 P 0 = 1 := Units.ext ((congrArg (fun v : Ω.toCoreArithmeticNs170.matrixLinearDef_1282ˣ => MatrixLinearPolyNs4.arithmeticAction _ v.1) u.zero).trans MatrixLinearPolyNs4.core_arithmetic_eq_lem_248)
  exact ⟨⟨X.convexMeasureDef_422 P D, u.IsConvexMeasureEqZeroPred10 P, zero, co, artin_galois_eq_zero_lem_818, val, val', fun I h h' ne => ne.elim (hom I h h') (hom' I h h'),
    u.convex_measure_eq_zero_lem_118 P⟩, X.convex_measure_eq_lem_3610 P D, fun ξ S hS => MatrixLinearPolyNs4.matrix_linear_eq_lem_13390 (u.convex_measure_mem_lem_134 P ξ) hS⟩

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem abs_lt_lem_300 (P : ConvexMeasureNs1122) (D : ℕ) {ω : ConvexMeasureSitesNs B} {β : B} {h : ℕ} (e : CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', ConvexMeasureNs1122.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem convex_measure_le_lem_2428 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [IsConvexMeasureLePred102, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem convex_measure_prop_lem_1254 (P : ConvexMeasureNs1122) {D s : ℕ} (hs : s ≤ p ^ D) {ω : ConvexMeasureSitesNs B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - IsConvexMeasureLePred102 p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D := by
    simpa using convex_measure_le_lem_2428 (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [IsConvexMeasureLePred102, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (abs_lt_lem_300 P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

namespace ConvexMeasureModNs
variable {M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {c s : ℕ} {w : CoreArithmeticNs106 M j c} {η : ℝ} (g : ConvexMeasureModNs w s η)
omit [Fintype B] in
private theorem mono : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem convex_measure_eq_lem_102 : g.lift ⊥ = ⊥ :=
  CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (L := g.N.Sub Unit) ((g.log_le_lem_776 ⊥).trans_eq (by rw [convex_measure_eq_zero_lem_754, mul_zero]))
end ConvexMeasureModNs

private theorem CoreArithmeticNs1034.convex_measure_le_lem_1652 (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) (S : Ω.Sub Unit) : matrixLinearDef_900 (X.mvpoly_poly_eq_lem_4 P S) ≤ 1 := by
  have top : matrixLinearDef_900 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.prop_fld_1436, ← convex_measure_eq_lem_1920, X.C.measurable_eq_fld_4 _ .univ, X.law, probReal_univ]
  have h₁ : matrixLinearDef_900 (S ⊓ X.M P) ≤ matrixLinearDef_900 (⊤ : Ω.Sub Unit) := tendsto_mono_exists_lem_2.monotone le_top
  have h₂ : 0 ≤ matrixLinearDef_900 (S ⊓ X.CoreArithmeticNs98 P) := ENNReal.toReal_nonneg
  rw [MatrixLinearPolyNs4.tensor_liouville_eq_lem_782]
  linarith

private theorem abs_sum_exists_lem_4 (T : Finset B) (ω : ConvexMeasureSitesNs B) : matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, polynomial_rings_prop_of_mvpoly_poly_lem_412, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Mod
variable {X : CoreArithmeticNs1034 p Ω j κ} {P : ConvexMeasureNs1122} {D c s : ℕ} {η : ℝ} {w : CoreArithmeticNs106 (X.CoreArithmeticNs1920 P) j (c + 1)} (g : ConvexMeasureModNs w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.core_arithmetic_prop_lem_12 H = X.mvpoly_poly_eq_lem_4 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_abs_le_lem_4 (d : B → ℕ) :
    MeasurableSet (P.PolynomialRingsNs1660 ∩ {ω : ConvexMeasureSitesNs B | ∀ β, |P.y ω β - IsConvexMeasureLePred102 p j D d β| ≤ 2}) := by
  refine P.measurable_abs_lt_lem.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_eq_lem_226).sub_const _).abs measurable_const

include hw
private theorem convex_measure_le_of_measurable_lem_40 {H : Set (B → ℕ)} {F : Set (ConvexMeasureSitesNs B)} (hF : MeasurableSet F)
    (h : CoreArithmeticNs1034.convex_measure_eq_lem_120 p P D H ∩ P.PolynomialRingsNs1660 ⊆ F) : w.G.core_arithmetic_prop_lem_12 H ≤ X.mvpoly_poly_eq_lem_4 P (X.C.cell F) :=
  (hw H).trans_le (X.convex_measure_le_of_measurable_lem_54 P (CoreArithmeticNs1034.measurable_eq_lem_144 P D H) hF h)

private theorem abs_le_lem_954 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.core_arithmetic_prop_lem_12 {d} ≤ g.lift (X.mvpoly_poly_eq_lem_4 P (X.C.cell (P.PolynomialRingsNs1660 ∩ {ω | ∀ β, |P.y ω β - IsConvexMeasureLePred102 p j D d β| ≤ 2}))) := by
  refine (g.abs_le_lem_1434 d).trans (g.mono (convex_measure_le_of_measurable_lem_40 hw (measurable_abs_le_lem_4 d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => convex_measure_prop_lem_1254 P hs (e β) (hh β)⟩

private theorem abs_exists_of_measurable_lem_4 (hs : s ≤ p ^ D) (E : Set (ConvexMeasureSitesNs B)) (hE : MeasurableSet E) : g.lift (X.mvpoly_poly_eq_lem_4 P (X.C.cell E)) ≤
    g.a.G.core_arithmetic_prop_lem_12 {d | ∃ ω ∈ E ∩ P.PolynomialRingsNs1660, ∀ β, |P.y ω β - IsConvexMeasureLePred102 p j D d β| ≤ 2} := by
  have cover : X.mvpoly_poly_eq_lem_4 P (X.C.cell E) ≤ w.G.core_arithmetic_prop_lem_12 {h | ∃ ω ∈ E ∩ P.PolynomialRingsNs1660, ∀ β, CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β} := by
    rw [hw]
    refine X.convex_measure_le_of_measurable_lem_54 P hE (CoreArithmeticNs1034.measurable_eq_lem_144 (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := CoreArithmeticNs1034.convex_measure_le_lem_2276 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.mono cover).trans ((g.abs_exists_lem_216 _).trans (g.a.G.matrix_linear_eq_zero_lem_30 ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => convex_measure_prop_lem_1254 P hs (e β) (hd β)⟩

private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) : IsConvexMeasureLePred102 p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.PolynomialRingsNs1660 ∩ {ω : ConvexMeasureSitesNs B | ∀ β, |P.y ω β - IsConvexMeasureLePred102 p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, sum_ne_zero_of_abs_lem⟩ => ?_
    have h₁ := (abs_le.1 (sum_ne_zero_of_abs_lem β)).1
    have h₂ := (hω.1 β).1
    simp only [ConvexMeasureNs1122.y, polynomial_rings_eq_lem_2610] at h₁ h₂
    linarith [(hω.2 β).2]
  have := abs_le_lem_954 g hw hs d
  rw [empty, X.C.measurable_le_lem_26, CoreArithmeticNs1034.mvpoly_poly_eq_lem_4, convex_measure_eq_lem_3434, g.convex_measure_eq_lem_102, le_bot_iff, MatrixLinearNs1280.core_arithmetic_prop_lem_12, MatrixLinearNs1280.supp_eq_lem_60,
    ConvexMeasureNs2020.core_arithmetic_iff_lem_976] at this
  exact hd this

private theorem move (u : ConvexMeasureModNs2 X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.mvpoly_poly_eq_lem_4 P S).matrixLinearDef_58 (w.U ξ).1 = X.mvpoly_poly_eq_lem_4 P (S.matrixLinearDef_58 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - IsConvexMeasureLePred102 p j D d β)) :
    (g.a.G.core_arithmetic_prop_lem_12 {d}).matrixLinearDef_58 (coreArithmeticDef_584 g.a.T (WittSubspaceNs1048.wittDef_82 p (CoreArithmeticNs2718 p) z)) ≤ g.lift (X.mvpoly_poly_eq_lem_4 P (X.Y z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (polynomial_rings_prop_of_mvpoly_poly_lem_412 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [polynomial_rings_prop_of_mvpoly_poly_lem_412], X.matrix_lt_lem_96, ← X.C.prop_fld_1436]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [abs_sum_exists_lem_4] using ha)
    rw [this, CoreArithmeticNs1034.mvpoly_poly_eq_lem_4, convex_measure_eq_lem_5424, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.CoreArithmeticNs918 : Set (ConvexMeasureSitesNs B)) := P.measurable_eq_lem_112
  have hL : MeasurableSet {ω : ConvexMeasureSitesNs B | a + c / (p : ℝ) ^ D ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 ω} :=
    measurableSet_le measurable_const (measurable_eq_lem_82 _ _)
  have cover : w.G.core_arithmetic_prop_lem_12 {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.mvpoly_poly_eq_lem_4 P (X.M P ⊓ X.Y 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.CoreArithmeticNs918 ∩ {ω | a + c / (p : ℝ) ^ D ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 ω}) := by
      rw [X.matrix_lt_lem_96]
      exact (X.C.measurable_eq_fld _ _ hM hL).symm
    rw [cut]
    refine convex_measure_le_of_measurable_lem_40 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - IsConvexMeasureLePred102 p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (abs_lt_lem_300 P D (e β))).2
      have h₂ := convex_measure_le_lem_2428 (j := j) D (hh β)
      have h₃ : P.y ω β ≤ IsConvexMeasureLePred102 p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [ConvexMeasureNs1122.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, abs_sum_exists_lem_4]
    linarith
  refine (g.move _ d).trans (g.mono ((ConvexMeasureNs2020.core_arithmetic_le_lem_2282 _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (convexMeasureDef_906 _ Unit).mono ((ConvexMeasureNs2020.core_arithmetic_le_lem_2282 _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Mod

theorem convex_measure_eventually_lem_60 (X : CoreArithmeticNs1034 p Ω j κ) {P : ConvexMeasureNs1122} (hP : P.ConvexMeasureSitesNs2 j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (ConvexMeasureModNs2 X D c) → Nonempty (TensorLiouvilleNs16 X P D) := by
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.matrix_linear_mem_of_mvpoly_poly_lem_134])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := convex_measure_nonempty_lem_16 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D h_eq_hyp_5872 h_step_hyp_41072 ⟨u⟩
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := tensor_liouville_eq_lem_190 u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.mvpoly_poly_eq_lem_4 P S)
    mono := g.mono.comp (convexMeasureDef_906 (X.convex_measure_le_lem_2610 P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, CoreArithmeticNs1034.mvpoly_poly_eq_lem_4, convex_measure_eq_lem_7474 _ ((Sub.matrix_mem_lem_262 _).trans_le h)]
    prop_fld_2162 S := congrArg g.lift (MatrixLinearPolyNs4.matrix_linear_eq_lem_5164 _ S)
    lift_top := by rw [CoreArithmeticNs1034.mvpoly_poly_eq_lem_4, convex_measure_eq_lem_5424, g.lift_top]
    prop_fld_1546 S := (MatrixLinearPolyNs4.tensor_liouville_eq_lem_782 _ S).ge.trans (g.prop_fld_1546 _)
    log_le_lem_776 S := by
      rw [← MatrixLinearPolyNs4.tensor_liouville_eq_lem_782 (X.convex_measure_le_lem_2610 P)]
      refine (g.log_le_lem_776 _).trans ?_
      nlinarith [X.convex_measure_le_lem_1652 P S]
    top := top g hw (h_eq_hyp_5872.trans pow)
    abs_le_lem_954 := abs_le_lem_954 g hw (h_eq_hyp_5872.trans pow)
    abs_exists_of_measurable_lem_4 := abs_exists_of_measurable_lem_4 g hw (h_eq_hyp_5872.trans pow)
    move := move g hw u (h_step_hyp_41072.trans pow) hU }⟩

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
