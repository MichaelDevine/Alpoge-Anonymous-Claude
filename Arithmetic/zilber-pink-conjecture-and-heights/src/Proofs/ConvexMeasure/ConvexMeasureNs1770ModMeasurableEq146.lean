module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770CardNcardAbsPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1770MeasurableEq82Part2
import Proofs.MatrixLinear.MatrixLinearPolyNs4PolyMatrixLinear668Part2
import Proofs.CoreArithmetic.ConvexMeasureNs2020ElementsCoreArithmeticLePart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ}

namespace CoreArithmeticNs1034
omit [DecidableEq B] in
private theorem measurable_eq_lem_146 (P : ConvexMeasureNs1122) : MeasurableSet (P.CoreArithmeticNs918 : Set (ConvexMeasureSitesNs B)) := by
  unfold ConvexMeasureNs1122.CoreArithmeticNs918 polynomial_rings_eq_lem_2610; measurability

omit [DecidableEq B] in
private theorem measurable_disjoint_iff_lem_4 (P : ConvexMeasureNs1122) : MeasurableSet (P.PolynomialRingsNs1660 : Set (ConvexMeasureSitesNs B)) := by
  unfold ConvexMeasureNs1122.PolynomialRingsNs1660 ConvexMeasureNs1122.IsAbsLePred50 polynomial_rings_eq_lem_2610; measurability

variable (X : CoreArithmeticNs1034 p Ω j κ)
theorem measurable_disjoint_iff_lem_2 : X.e Set.univ = 1 ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → X.e (E ∩ F) = X.e E * X.e F) ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → X.e (E ∪ F) = X.e E + X.e F) ∧
    (∀ E, MeasurableSet E → Sub.matrixLinearDef_58 (X.e E) ⊤ = X.C.cell E) ∧
    ∀ S, X.C.ConvexMeasureShiftNs2 S ↔ ∀ E, MeasurableSet E → Sub.matrixLinearDef_58 (X.e E) S ≤ S :=
  (measurable_disjoint_iff_lem X.C).choose_spec
theorem convex_measure_le_lem_2610 (P : ConvexMeasureNs1122) : X.CoreArithmeticNs98 P ≤ X.M P :=
  X.C.convex_measure_le_of_measurable_lem_48 ((measurable_eq_lem_146 P).diff (measurable_disjoint_iff_lem_4 P)) (measurable_eq_lem_146 P) Set.diff_subset.eventuallyLE
abbrev CoreArithmeticNs1920 (P : ConvexMeasureNs1122) : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p) := Ω.sumDef_48 (X.CoreArithmeticNs98 P) (X.M P) (X.convex_measure_le_lem_2610 P)
abbrev mvpoly_poly_eq_lem_4 (P : ConvexMeasureNs1122) (S : Ω.Sub Unit) : (X.CoreArithmeticNs1920 P).Sub Unit := convexMeasureDef_906 (X.convex_measure_le_lem_2610 P) Unit S
def matrix_linear_eq_of_finrank_lem (P : ConvexMeasureNs1122) (D : ℕ) (ω : ConvexMeasureSitesNs B) (β : B) : ℤ :=
  ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(ω β).1 * (p : ℝ) ^ D⌋

private theorem convex_measure_le_of_measurable_lem_16 {E F : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ⊆ F) : X.C.cell E ≤ X.C.cell F :=
  X.C.convex_measure_le_of_measurable_lem_48 hE hF h.eventuallyLE

private theorem convex_measure_eq_of_measurable_lem_84 {E F : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (X.C.cell F).matrixLinearDef_58 (X.e E) = X.C.cell (E ∩ F) := by
  rw [← X.measurable_disjoint_iff_lem_2.2.2.2.1 F hF, ← Sub.matrix_linear_eq_lem_2128, ← X.measurable_disjoint_iff_lem_2.2.1 E F hE hF,
    X.measurable_disjoint_iff_lem_2.2.2.2.1 _ (hE.inter hF)]

private def Stab (f : Ω.toCoreArithmeticNs170.matrixLinearDef_1282) (E : Set (ConvexMeasureSitesNs B)) : Prop :=
  MeasurableSet E ∧ (X.C.cell E).matrixLinearDef_58 f ≤ X.C.cell E

variable {X} in
private theorem Stab.convex_measure_eq_lem_2 {f : Ω.toCoreArithmeticNs170.matrixLinearDef_1282} {E F : Set (ConvexMeasureSitesNs B)} (hE : X.Stab f E)
    (hF : X.Stab f F) : X.Stab f (E ∩ F) :=
  ⟨hE.1.inter hF.1, by
    rw [X.C.measurable_eq_fld _ _ hE.1 hF.1]
    exact le_inf (((Sub.submodule_eq_lem_330 f).monotone_l inf_le_left).trans hE.2)
      (((Sub.submodule_eq_lem_330 f).monotone_l inf_le_right).trans hF.2)⟩

variable {X} in
private theorem Stab.convex_measure_prop_of_measurable_lem {f : Ω.toCoreArithmeticNs170.matrixLinearDef_1282} {E F : Set (ConvexMeasureSitesNs B)} (hE : X.Stab f E)
    (hF : X.Stab f F) : X.Stab f (E ∪ F) :=
  ⟨hE.1.union hF.1, by
    rw [X.C.measurable_eq_fld_2 _ _ hE.1 hF.1, (Sub.submodule_eq_lem_330 f).l_sup]; exact sup_le_sup hE.2 hF.2⟩

private theorem convex_measure_mem_lem_70 {f : Ω.toCoreArithmeticNs170.matrixLinearDef_1282} {E : B → Set (ConvexMeasureSitesNs B)} (hE : ∀ β, X.Stab f (E β))
    (s : Finset B) : X.Stab f (⋂ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [X.C.prop_fld_1436]⟩
  | insert b s _ ih => rw [Finset.set_biInter_insert]; exact (hE b).convex_measure_eq_lem_2 ih

private theorem convex_measure_mem_lem_272 {f : Ω.toCoreArithmeticNs170.matrixLinearDef_1282} {E : B → Set (ConvexMeasureSitesNs B)} (hE : ∀ β, X.Stab f (E β))
    (s : Finset B) : X.Stab f (⋃ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [X.C.measurable_le_lem_26, (Sub.submodule_eq_lem_330 f).l_bot]⟩
  | insert b s _ ih => rw [Finset.set_biUnion_insert]; exact (hE b).convex_measure_prop_of_measurable_lem ih

private theorem convex_measure_prop_of_measurable_lem_10 {f : Ω.toCoreArithmeticNs170.matrixLinearDef_1282} {E : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E)
    (h : Commute f (X.e E)) : X.Stab f E :=
  ⟨hE, by
    rw [← X.measurable_disjoint_iff_lem_2.2.2.2.1 E hE, ← Sub.matrix_linear_eq_lem_2128, h.eq]; exact ConvexMeasureNs2020.core_arithmetic_iff_lem_656 _ _⟩

private theorem convex_measure_mem_of_measurable_abs_lem_2 (P : ConvexMeasureNs1122) {f : Ω.toCoreArithmeticNs170.matrixLinearDef_1282}
    (core_arithmetic_eq_lem_15176 : ∀ F : Set (B → ℝ), MeasurableSet F → Commute f (X.e (polynomial_rings_eq_lem_2610 ⁻¹' F)))
    (hx : ∀ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).matrixLinearDef_58 f ≤ X.C.cell {ω | a ≤ (ω β).2}) :
    f ∈ matrixLinearDef_1238 (X.CoreArithmeticNs98 P) (X.M P) := by
  have v : ∀ β (a : ℝ), X.Stab f {ω | a ≤ polynomial_rings_eq_lem_2610 ω β} := fun β a =>
    X.convex_measure_prop_of_measurable_lem_10 (by unfold polynomial_rings_eq_lem_2610; measurability)
      (core_arithmetic_eq_lem_15176 {x | a ≤ x β} (measurableSet_le measurable_const (measurable_pi_apply β)))
  have x : ∀ β (a : ℝ), X.Stab f {ω | a ≤ (ω β).2} := fun β a =>
    ⟨measurableSet_le measurable_const (by fun_prop), hx β a⟩
  have hM : X.Stab f P.CoreArithmeticNs918 := by
    convert X.convex_measure_mem_lem_70 (fun β => (v β P.A).convex_measure_eq_lem_2 (x β 0)) Finset.univ using 1
    ext; simp [ConvexMeasureNs1122.CoreArithmeticNs918]
  have hK : X.Stab f (P.CoreArithmeticNs918 \ P.PolynomialRingsNs1660) := by
    convert hM.convex_measure_eq_lem_2 (X.convex_measure_mem_lem_272 (fun β => (v β (P.A + P.Δ)).convex_measure_prop_of_measurable_lem (x β P.R)) Finset.univ)
      using 1
    ext ω; simp only [ConvexMeasureNs1122.CoreArithmeticNs918, ConvexMeasureNs1122.PolynomialRingsNs1660, ConvexMeasureNs1122.IsAbsLePred50, Set.mem_diff, Set.mem_inter_iff, Set.mem_iUnion,
      Set.mem_setOf_eq, Set.mem_union, Finset.mem_univ, exists_const]; grind
  exact show _ ∧ _ from ⟨hM.2, hK.2⟩

private theorem poly_mem_lem_46 (P : ConvexMeasureNs1122) {E : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E) :
    X.e E ∈ matrixLinearDef_1238 (X.CoreArithmeticNs98 P) (X.M P) :=
  show _ ∧ _ from ⟨(X.measurable_disjoint_iff_lem_2.2.2.2.2 _).1 (X.C.measurable_iff_lem_8 (measurable_eq_lem_146 P)) E hE,
    (X.measurable_disjoint_iff_lem_2.2.2.2.2 _).1 (X.C.measurable_iff_lem_8 ((measurable_eq_lem_146 P).diff (measurable_disjoint_iff_lem_4 P))) E hE⟩

private theorem convex_measure_le_of_measurable_lem_54 (P : ConvexMeasureNs1122) {E F : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.PolynomialRingsNs1660 ⊆ F) : X.mvpoly_poly_eq_lem_4 P (X.C.cell E) ≤ X.mvpoly_poly_eq_lem_4 P (X.C.cell F) := by
  refine (MatrixLinearPolyNs4.matrix_linear_iff_lem_606 _).2 ?_
  rw [CoreArithmeticNs1034.M, CoreArithmeticNs1034.CoreArithmeticNs98, ← X.C.measurable_eq_fld _ _ hE (measurable_eq_lem_146 P), ← X.C.measurable_eq_fld _ _ hF (measurable_eq_lem_146 P),
    ← X.C.measurable_eq_fld_2 _ _ (hF.inter (measurable_eq_lem_146 P)) ((measurable_eq_lem_146 P).diff (measurable_disjoint_iff_lem_4 P))]
  refine X.convex_measure_le_of_measurable_lem_16 (hE.inter (measurable_eq_lem_146 P)) ((hF.inter (measurable_eq_lem_146 P)).union ((measurable_eq_lem_146 P).diff (measurable_disjoint_iff_lem_4 P)))
    fun ω ⟨e, m⟩ => ?_
  by_cases g : ω ∈ P.PolynomialRingsNs1660
  exacts [.inl ⟨h ⟨e, g⟩, m⟩, .inr ⟨m, g⟩]

private def measurableDef_2 (P : ConvexMeasureNs1122) (E : Set (ConvexMeasureSitesNs B)) : (X.CoreArithmeticNs1920 P).toCoreArithmeticNs170.matrixLinearDef_1282 :=
  MatrixLinearPolyNs4.arithmeticAction (X.convex_measure_le_lem_2610 P) (X.e E)

private theorem convex_measure_eq_of_measurable_lem_66 (P : ConvexMeasureNs1122) {E : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E) :
    Sub.matrixLinearDef_58 (X.measurableDef_2 P E) ⊤ = X.mvpoly_poly_eq_lem_4 P (X.C.cell E) := by
  rw [measurableDef_2, ← MatrixLinearPolyNs4.matrix_linear_eq_lem_10688 (X.convex_measure_le_lem_2610 P), MatrixLinearPolyNs4.matrix_linear_eq_lem_13390 (X.poly_mem_lem_46 P hE) le_rfl,
    show (X.M P).matrixLinearDef_58 (X.e E) = _ from X.convex_measure_eq_of_measurable_lem_84 hE (measurable_eq_lem_146 P)]
  exact le_antisymm (X.convex_measure_le_of_measurable_lem_54 P (hE.inter (measurable_eq_lem_146 P)) hE fun _ h => h.1.1)
    (X.convex_measure_le_of_measurable_lem_54 P hE (hE.inter (measurable_eq_lem_146 P)) fun _ h => ⟨h.1, fun β => ⟨(h.2.1 β).1, (h.2.2 β).1⟩⟩)

private theorem measurable_eq_zero_lem_10 (P : ConvexMeasureNs1122) {E : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E)
    (h : E ∩ P.PolynomialRingsNs1660 ⊆ ∅) : X.measurableDef_2 P E = 0 :=
  ConvexMeasureNs2020.core_arithmetic_iff_lem_976.1 <| by
    rw [X.convex_measure_eq_of_measurable_lem_66 P hE]
    exact le_bot_iff.1 ((X.convex_measure_le_of_measurable_lem_54 P hE .empty h).trans_eq
      (by rw [X.C.measurable_le_lem_26]; exact convex_measure_eq_lem_3434 _ _))

private theorem convex_measure_eq_of_measurable_lem_140 (P : ConvexMeasureNs1122) {E F : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) : X.measurableDef_2 P (E ∩ F) = X.measurableDef_2 P E * X.measurableDef_2 P F := by
  rw [measurableDef_2, measurableDef_2, measurableDef_2, X.measurable_disjoint_iff_lem_2.2.1 E F hE hF, MatrixLinearPolyNs4.core_arithmetic_eq_lem_24950 (X.poly_mem_lem_46 P hE) (X.poly_mem_lem_46 P hF)]

private theorem convex_measure_eq_of_measurable_disjoint_lem_2 (P : ConvexMeasureNs1122) {E F : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : Disjoint E F) : X.measurableDef_2 P (E ∪ F) = X.measurableDef_2 P E + X.measurableDef_2 P F := by
  rw [measurableDef_2, measurableDef_2, measurableDef_2, X.measurable_disjoint_iff_lem_2.2.2.1 E F hE hF h, MatrixLinearPolyNs4.matrix_eq_zero_lem_80 (X.poly_mem_lem_46 P hE) (X.poly_mem_lem_46 P hF)]

private theorem convex_measure_eq_of_measurable_lem_136 (P : ConvexMeasureNs1122) {E F : Set (ConvexMeasureSitesNs B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.PolynomialRingsNs1660 = F ∩ P.PolynomialRingsNs1660) : X.measurableDef_2 P E = X.measurableDef_2 P F := by
  have k : ∀ G, MeasurableSet G → X.measurableDef_2 P G = X.measurableDef_2 P (G ∩ P.PolynomialRingsNs1660) := fun G hG => by
    rw [← add_zero (X.measurableDef_2 P (G ∩ P.PolynomialRingsNs1660)), ← X.measurable_eq_zero_lem_10 P (hG.diff (measurable_disjoint_iff_lem_4 P)) fun _ h => h.1.2 h.2,
      ← X.convex_measure_eq_of_measurable_disjoint_lem_2 P (hG.inter (measurable_disjoint_iff_lem_4 P)) (hG.diff (measurable_disjoint_iff_lem_4 P))
        (Set.disjoint_left.2 fun _ a b => b.2 a.2), Set.inter_union_diff]
  rw [k E hE, k F hF, h]

variable (p) in
private def convex_measure_eq_lem_120 (P : ConvexMeasureNs1122) (D : ℕ) (H : Set (B → ℕ)) : Set (ConvexMeasureSitesNs B) :=
  {ω | ∃ h ∈ H, ∀ β, matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_prime_eq_lem_2 (D : ℕ) : Measurable fun (ω : ConvexMeasureSitesNs B) (β : B) => ⌊(ω β).1 * (p : ℝ) ^ D⌋ :=
  measurable_pi_iff.2 fun _ => Measurable.floor (by fun_prop)

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_eq_lem_162 (D : ℕ) (k : B → ℤ) : MeasurableSet (polynomial_rings_prop_lem_952 (p := p) D k) :=
  measurable_prime_eq_lem_2 (p := p) D (MeasurableSet.of_discrete (s := {k' : B → ℤ | ∀ β, k' β = k β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_eq_lem_144 (P : ConvexMeasureNs1122) (D : ℕ) (H : Set (B → ℕ)) :
    MeasurableSet (convex_measure_eq_lem_120 p P D H) :=
  measurable_prime_eq_lem_2 (p := p) D (MeasurableSet.of_discrete
    (s := {k : B → ℤ | ∃ h ∈ H, ∀ β, ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - k β = h β}))

variable (p) in
private def core_arithmetic_eq_of_matrix_lem_476 (P : ConvexMeasureNs1122) (D : ℕ) (h : B → ℕ) : B → ℤ :=
  fun β => ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - h β

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem prime_eq_lem_268 (P : ConvexMeasureNs1122) (D : ℕ) (h : B → ℕ) :
    convex_measure_eq_lem_120 p P D {h} = polynomial_rings_prop_lem_952 (p := p) D (core_arithmetic_eq_of_matrix_lem_476 p P D h) := by
  ext; simp only [convex_measure_eq_lem_120, polynomial_rings_prop_lem_952, core_arithmetic_eq_of_matrix_lem_476, matrix_linear_eq_of_finrank_lem, Set.mem_singleton_iff, exists_eq_left, Set.mem_setOf_eq]
  exact forall_congr' fun _ => by omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem disjoint_prop_lem_26 (P : ConvexMeasureNs1122) (D : ℕ) {H H' : Set (B → ℕ)} (h : Disjoint H H') :
    Disjoint (convex_measure_eq_lem_120 p P D H) (convex_measure_eq_lem_120 p P D H') :=
  Set.disjoint_left.2 fun _ ⟨a, ha, matrix_linear_eq_lem_13958⟩ ⟨b, hb, artin_galois_le_lem_2990⟩ => Set.disjoint_left.1 h ha
    ((funext fun β => Nat.cast_injective ((matrix_linear_eq_lem_13958 β).symm.trans (artin_galois_le_lem_2990 β)) : a = b) ▸ hb)

variable (p B) in
private def box (P : ConvexMeasureNs1122) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem convex_measure_le_lem_2276 (P : ConvexMeasureNs1122) (D : ℕ) {ω : ConvexMeasureSitesNs B} (hω : ω ∈ P.PolynomialRingsNs1660) :
    ω ∈ convex_measure_eq_lem_120 p P D (box B p P D) := by
  have b : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have := hω.1 β; have := hω.2 β; unfold polynomial_rings_eq_lem_2610 at *
    exact ⟨Int.floor_mono (by gcongr; linarith), Int.floor_mono (by gcongr; linarith)⟩
  refine ⟨fun β => (matrix_linear_eq_of_finrank_lem (p := p) P D ω β).toNat,
    Fintype.mem_piFinset.2 fun β => Finset.mem_range.2 ?_, fun β => ?_⟩ <;>
    have := b β <;> (try dsimp only) <;> unfold matrix_linear_eq_of_finrank_lem <;> omega

omit [Fact p.Prime] in
private theorem convex_measure_eq_lem_166 (P : ConvexMeasureNs1122) (D : ℕ) (H : Set (B → ℕ)) :
    convex_measure_eq_lem_120 p P D (H ∩ box B p P D) ∩ P.PolynomialRingsNs1660 = convex_measure_eq_lem_120 p P D H ∩ P.PolynomialRingsNs1660 := by
  ext ω
  refine ⟨fun ⟨⟨h, hh, e⟩, r⟩ => ⟨⟨h, hh.1, e⟩, r⟩, fun ⟨⟨h, hh, e⟩, r⟩ => ⟨?_, r⟩⟩
  obtain ⟨h', hb, e'⟩ := convex_measure_le_lem_2276 P D r
  exact ⟨h, ⟨hh, (funext fun β => Nat.cast_injective ((e β).symm.trans (e' β)) : h = h') ▸ hb⟩, e⟩

private theorem sum_mem_lem_2124 (P : ConvexMeasureNs1122) (D : ℕ) (s : Finset (B → ℕ)) :
    ∑ h ∈ s, X.measurableDef_2 P (convex_measure_eq_lem_120 p P D {h}) = X.measurableDef_2 P (convex_measure_eq_lem_120 p P D s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (X.measurable_eq_zero_lem_10 P (measurable_eq_lem_144 P D _) fun _ ⟨⟨_, h, _⟩, _⟩ => by simp at h).symm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← X.convex_measure_eq_of_measurable_disjoint_lem_2 P (measurable_eq_lem_144 P D _)
      (measurable_eq_lem_144 P D _) (disjoint_prop_lem_26 P D (Set.disjoint_singleton_left.2 ha))]
    congr 1; ext; simp [convex_measure_eq_lem_120, or_and_right, exists_or]

private theorem convex_measure_mem_lem_286 (P : ConvexMeasureNs1122) (D : ℕ) (h : B → ℕ) (ne : X.measurableDef_2 P (convex_measure_eq_lem_120 p P D {h}) ≠ 0) :
    h ∈ box B p P D := by
  by_contra hb
  refine ne (X.measurable_eq_zero_lem_10 P (measurable_eq_lem_144 P D _) ?_)
  rw [← convex_measure_eq_lem_166, Set.singleton_inter_eq_empty.2 hb]
  exact fun _ ⟨⟨_, h, _⟩, _⟩ => h

private def convexMeasureDef_460 (P : ConvexMeasureNs1122) (D : ℕ) : (B → ℕ) →₀ (X.CoreArithmeticNs1920 P).toCoreArithmeticNs170.matrixLinearDef_1282 :=
  Finsupp.onFinset (box B p P D) (fun h => X.measurableDef_2 P (convex_measure_eq_lem_120 p P D {h})) (X.convex_measure_mem_lem_286 P D)

private theorem convex_measure_eq_lem_7184 (P : ConvexMeasureNs1122) (D : ℕ) : (X.convexMeasureDef_460 P D).sum (fun _ f => f) = 1 := by
  rw [convexMeasureDef_460, Finsupp.onFinset_sum _ fun _ => rfl, X.sum_mem_lem_2124,
    X.convex_measure_eq_of_measurable_lem_136 P (measurable_eq_lem_144 P D _) .univ (by
      ext ω; exact ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨convex_measure_le_lem_2276 P D h.2, h.2⟩⟩),
    measurableDef_2, X.measurable_disjoint_iff_lem_2.1, MatrixLinearPolyNs4.core_arithmetic_eq_lem_248]

private def convexMeasureDef_422 (P : ConvexMeasureNs1122) (D : ℕ) : MatrixLinearNs1280 (X.CoreArithmeticNs1920 P) (B → ℕ) where
  π := X.convexMeasureDef_460 P D
  idem h := (X.convex_measure_eq_of_measurable_lem_140 P (measurable_eq_lem_144 P D _) (measurable_eq_lem_144 P D _)).symm.trans
    (by rw [Set.inter_self]; rfl)
  matrix_linear_eq_zero_lem_1342 h h' ne := (X.convex_measure_eq_of_measurable_lem_140 P (measurable_eq_lem_144 P D _) (measurable_eq_lem_144 P D _)).symm.trans (by
    rw [(disjoint_prop_lem_26 P D (Set.disjoint_singleton.2 ne)).inter_eq]
    exact X.measurable_eq_zero_lem_10 P .empty Set.inter_subset_left)
  total := X.convex_measure_eq_lem_7184 P D

private theorem convex_measure_eq_lem_1722 (P : ConvexMeasureNs1122) (D : ℕ) (h : B → ℕ) :
    (X.convexMeasureDef_422 P D).π h = MatrixLinearPolyNs4.arithmeticAction (X.convex_measure_le_lem_2610 P) (X.e (polynomial_rings_prop_lem_952 (p := p) D (core_arithmetic_eq_of_matrix_lem_476 p P D h))) :=
  congrArg (MatrixLinearPolyNs4.arithmeticAction (X.convex_measure_le_lem_2610 P) ∘ X.e) (prime_eq_lem_268 P D h)

private theorem convex_measure_eq_lem_3610 (P : ConvexMeasureNs1122) (D : ℕ) (H : Set (B → ℕ)) :
    (X.convexMeasureDef_422 P D).core_arithmetic_prop_lem_12 H = X.mvpoly_poly_eq_lem_4 P (X.C.cell (convex_measure_eq_lem_120 p P D H)) := by
  classical
  have e : (X.convexMeasureDef_422 P D).card_abs_prod_le_lem H = ∑ h ∈ box B p P D, if h ∈ H then X.measurableDef_2 P (convex_measure_eq_lem_120 p P D {h}) else 0 :=
    Finsupp.onFinset_sum (X.convex_measure_mem_lem_286 P D) fun _ => ite_self _
  rw [MatrixLinearNs1280.core_arithmetic_prop_lem_12, e, ← Finset.sum_filter, X.sum_mem_lem_2124,
    X.convex_measure_eq_of_measurable_lem_136 P (measurable_eq_lem_144 P D _) (measurable_eq_lem_144 P D H) (by
      rw [← convex_measure_eq_lem_166 P D H]; congr 2; ext; simp [and_comm]),
    X.convex_measure_eq_of_measurable_lem_66 P (measurable_eq_lem_144 P D H)]

private theorem artin_galois_exists_of_card_lem (P : ConvexMeasureNs1122) {D : ℕ} {F : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p) → Ω.toCoreArithmeticNs170.matrixLinearDef_1282}
    (hF : X.IsSuppExistsPred D F) (keep : ∀ ξ, F ξ ∈ matrixLinearDef_1238 (X.CoreArithmeticNs98 P) (X.M P)) :
    ∃ co : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ (X.CoreArithmeticNs1920 P).toCoreArithmeticNs170.matrixLinearDef_1282,
      (∀ ξ, MatrixLinearPolyNs4.arithmeticAction (X.convex_measure_le_lem_2610 P) (F ξ) = coreArithmeticDef_584 co ξ) ∧
      ∀ I h h', (X.convexMeasureDef_422 P D).π h' * co I * (X.convexMeasureDef_422 P D).π h ≠ 0 →
        ∀ β, h' β * p ^ j β = h β * p ^ j β + WittSubspaceNs1048.absDef_436 p I β := by
  refine MatrixLinearPolyNs4.witt_poly_coeff_eq_lem_2 (X.convexMeasureDef_422 P D) _ _ fun h h' => ?_
  obtain ⟨co, hw, core_arithmetic_eq_lem_15176⟩ := hF (core_arithmetic_eq_of_matrix_lem_476 p P D h) (core_arithmetic_eq_of_matrix_lem_476 p P D h')
  have artin_galois_le_lem_818 := fun k => X.poly_mem_lem_46 P (measurable_eq_lem_162 (p := p) D k)
  have m : ∀ I, co I ∈ matrixLinearDef_1238 (X.CoreArithmeticNs98 P) (X.M P) := MatrixLinearPolyNs4.witt_subspace_mem_of_submodule_lem co
    (matrixLinearDef_1238 _ _).toSubmodule fun ξ => by
      rw [← core_arithmetic_eq_lem_15176, Subalgebra.mem_toSubmodule]; exact mul_mem (mul_mem (artin_galois_le_lem_818 _) (keep ξ)) (artin_galois_le_lem_818 _)
  refine ⟨co.mapRange (MatrixLinearPolyNs4.arithmeticAction (X.convex_measure_le_lem_2610 P)) MatrixLinearPolyNs4.matrix_eq_zero_lem_84,
    fun I hI β => ?_, fun ξ => ?_⟩
  · have := hw I (Finsupp.support_mapRange hI) β; simp only [core_arithmetic_eq_of_matrix_lem_476] at this
    zify; linear_combination (-1 : ℤ) * this
  · rw [X.convex_measure_eq_lem_1722, X.convex_measure_eq_lem_1722, ← MatrixLinearPolyNs4.core_arithmetic_eq_lem_24950 (artin_galois_le_lem_818 _) (keep ξ),
      ← MatrixLinearPolyNs4.core_arithmetic_eq_lem_24950 (mul_mem (artin_galois_le_lem_818 _) (keep ξ)) (artin_galois_le_lem_818 _), core_arithmetic_eq_lem_15176, MatrixLinearPolyNs4.matrix_linear_eq_lem_492 _ _ m]

private theorem convex_measure_prop_of_abs_lem_16 {D c : ℕ} {f : Ω.toCoreArithmeticNs170.matrixLinearDef_1282} {β : B} (hf : ∀ a : ℝ,
      (X.C.cell {ω | a ≤ (ω β).1}).matrixLinearDef_58 f ≤ X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1})
    {k k' : B → ℤ} (h : k' β + c < k β) :
    X.e (polynomial_rings_prop_lem_952 (p := p) D k') * f * X.e (polynomial_rings_prop_lem_952 (p := p) D k) = 0 := by
  have witt_subspace_eq_lem_2366 : ∀ a : ℝ, MeasurableSet {ω : ConvexMeasureSitesNs B | a ≤ (ω β).1} := fun a =>
    measurableSet_le measurable_const (by fun_prop)
  have q : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  refine ConvexMeasureNs2020.core_arithmetic_iff_lem_976.1 (le_bot_iff.1 ?_)
  rw [Sub.matrix_linear_eq_lem_2128, Sub.matrix_linear_eq_lem_2128, X.measurable_disjoint_iff_lem_2.2.2.2.1 _ (measurable_eq_lem_162 D k)]
  refine ((Sub.submodule_eq_lem_330 _).monotone_l (((Sub.submodule_eq_lem_330 f).monotone_l
    (X.convex_measure_le_of_measurable_lem_16 (measurable_eq_lem_162 D k) (witt_subspace_eq_lem_2366 (k β / (p : ℝ) ^ D)) fun ω hω => ?_)).trans
      (hf _))).trans ?_
  · rw [Set.mem_setOf_eq, div_le_iff₀ q, ← hω β]; exact Int.floor_le _
  rw [X.convex_measure_eq_of_measurable_lem_84 (measurable_eq_lem_162 D k') (witt_subspace_eq_lem_2366 _), ← X.C.measurable_le_lem_26]
  refine X.convex_measure_le_of_measurable_lem_16 ((measurable_eq_lem_162 D k').inter (witt_subspace_eq_lem_2366 _)) .empty fun ω ⟨e, l⟩ => ?_
  rw [Set.mem_setOf_eq, ← sub_div, div_le_iff₀ q] at l
  have := Int.le_floor.2 (show ((k β - c : ℤ) : ℝ) ≤ (ω β).1 * (p : ℝ) ^ D by push_cast; exact l)
  rw [e β] at this; omega
end CoreArithmeticNs1034

namespace ConvexMeasureModNs2
variable {X : CoreArithmeticNs1034 p Ω j κ} {D c : ℕ} (u : ConvexMeasureModNs2 X D c) (P : ConvexMeasureNs1122)
private theorem convex_measure_mem_lem_134 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) :
    (u.U ξ).1 ∈ matrixLinearDef_1238 (X.CoreArithmeticNs98 P) (X.M P) :=
  X.convex_measure_mem_of_measurable_abs_lem_2 P (u.measurable_fld_2 ξ) fun β a => (u.abs_le_fld_8 ξ β a).le

private theorem convex_measure_mem_lem_6 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) :
    (u.U ξ)⁻¹.1 ∈ matrixLinearDef_1238 (X.CoreArithmeticNs98 P) (X.M P) :=
  X.convex_measure_mem_of_measurable_abs_lem_2 P (fun F hF => (u.measurable_fld_2 ξ F hF).units_inv_left) fun β a => by
    conv_lhs => rw [← u.abs_le_fld_8 ξ β a]
    rw [← Sub.matrix_linear_eq_lem_2128, Units.inv_mul, Sub.matrix_linear_eq_lem_11784]

private def IsConvexMeasureEqZeroPred10 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) : (X.CoreArithmeticNs1920 P).toCoreArithmeticNs170.matrixLinearDef_1282ˣ :=
  MatrixLinearPolyNs4.matrixLinearDef_358 (u.U ξ) (u.convex_measure_mem_lem_134 P ξ) (u.convex_measure_mem_lem_6 P ξ)

private theorem convex_measure_eq_zero_lem_118 (ξ ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) (h h' : B → ℕ) (β : B)
    (hh : h β + (c + 1) < h' β) :
    (X.convexMeasureDef_422 P D).π h' * ((u.IsConvexMeasureEqZeroPred10 P ε)⁻¹ * (u.IsConvexMeasureEqZeroPred10 P ξ)⁻¹ * u.IsConvexMeasureEqZeroPred10 P (ξ + ε)).1 * (X.convexMeasureDef_422 P D).π h = 0 := by
  have w : ((u.U ε)⁻¹ * (u.U ξ)⁻¹ * u.U (ξ + ε)).1 ∈ matrixLinearDef_1238 (X.CoreArithmeticNs98 P) (X.M P) := by
    simpa only [Units.val_mul] using mul_mem (mul_mem (u.convex_measure_mem_lem_6 P ε) (u.convex_measure_mem_lem_6 P ξ)) (u.convex_measure_mem_lem_134 P _)
  have : ((u.IsConvexMeasureEqZeroPred10 P ε)⁻¹ * (u.IsConvexMeasureEqZeroPred10 P ξ)⁻¹ * u.IsConvexMeasureEqZeroPred10 P (ξ + ε)).1 =
      MatrixLinearPolyNs4.arithmeticAction (X.convex_measure_le_lem_2610 P) ((u.U ε)⁻¹ * (u.U ξ)⁻¹ * u.U (ξ + ε)).1 := by
    simp only [Units.val_mul]
    rw [MatrixLinearPolyNs4.core_arithmetic_eq_lem_24950 (mul_mem (u.convex_measure_mem_lem_6 P ε) (u.convex_measure_mem_lem_6 P ξ)) (u.convex_measure_mem_lem_134 P _),
      MatrixLinearPolyNs4.core_arithmetic_eq_lem_24950 (u.convex_measure_mem_lem_6 P ε) (u.convex_measure_mem_lem_6 P ξ)]; rfl
  rw [X.convex_measure_eq_lem_1722, X.convex_measure_eq_lem_1722, this, ← MatrixLinearPolyNs4.core_arithmetic_eq_lem_24950 (X.poly_mem_lem_46 P (CoreArithmeticNs1034.measurable_eq_lem_162 D _)) w,
    ← MatrixLinearPolyNs4.core_arithmetic_eq_lem_24950 (mul_mem (X.poly_mem_lem_46 P (CoreArithmeticNs1034.measurable_eq_lem_162 D _)) w)
      (X.poly_mem_lem_46 P (CoreArithmeticNs1034.measurable_eq_lem_162 D _)),
    X.convex_measure_prop_of_abs_lem_16 (u.IsAbsPropPred42 ξ ε β) (by simp only [CoreArithmeticNs1034.core_arithmetic_eq_of_matrix_lem_476]; omega), MatrixLinearPolyNs4.matrix_eq_zero_lem_84]
end ConvexMeasureModNs2

theorem tensor_liouville_eq_lem_190 {X : CoreArithmeticNs1034 p Ω j κ} {D c : ℕ} (u : ConvexMeasureModNs2 X D c) (P : ConvexMeasureNs1122) :
    ∃ w : CoreArithmeticNs106 (X.CoreArithmeticNs1920 P) j (c + 1),
      (∀ H : Set (B → ℕ),
        w.G.core_arithmetic_prop_lem_12 H = X.mvpoly_poly_eq_lem_4 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β})) ∧
      ∀ ξ S, S ≤ X.M P → (X.mvpoly_poly_eq_lem_4 P S).matrixLinearDef_58 (w.U ξ).1 = X.mvpoly_poly_eq_lem_4 P (S.matrixLinearDef_58 (u.U ξ).1) := by
  obtain ⟨co, matrix_linear_eq_lem_10524, hh⟩ := X.artin_galois_exists_of_card_lem P u.poly (u.convex_measure_mem_lem_134 P)
  obtain ⟨artin_galois_eq_zero_lem_818, h_le_hyp_13870, hh'⟩ := X.artin_galois_exists_of_card_lem P u.prop_fld_1458 (u.convex_measure_mem_lem_6 P)
  exact ⟨⟨X.convexMeasureDef_422 P D, u.IsConvexMeasureEqZeroPred10 P, Units.ext ((congrArg (fun v : Ω.toCoreArithmeticNs170.matrixLinearDef_1282ˣ =>
      MatrixLinearPolyNs4.arithmeticAction (X.convex_measure_le_lem_2610 P) v.1) u.zero).trans MatrixLinearPolyNs4.core_arithmetic_eq_lem_248), co, artin_galois_eq_zero_lem_818, matrix_linear_eq_lem_10524, h_le_hyp_13870,
    fun I h h' ne => ne.elim (hh I h h') (hh' I h h'), u.convex_measure_eq_zero_lem_118 P⟩,
    X.convex_measure_eq_lem_3610 P D, fun ξ S hS => MatrixLinearPolyNs4.matrix_linear_eq_lem_13390 (u.convex_measure_mem_lem_134 P ξ) hS⟩

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem abs_lt_lem_300 (P : ConvexMeasureNs1122) (D : ℕ) {ω : ConvexMeasureSitesNs B} {β : B} {h : ℕ}
    (e : CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h) : |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have := congrArg (Int.cast : ℤ → ℝ) e; push_cast [CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem] at this
  have := Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D)
  have := Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D)
  have := Int.floor_le ((ω β).1 * (p : ℝ) ^ D)
  have := Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)
  rw [abs_lt, ConvexMeasureNs1122.y, sub_mul]; constructor <;> linarith

omit [Fintype B] [DecidableEq B] in
private theorem convex_measure_eq_lem_918 (D : ℕ) (d : B → ℕ) (β : B) :
    IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
  have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  unfold IsConvexMeasureLePred102; rw [pow_add]; field_simp

omit [Fintype B] [DecidableEq B] in
private theorem convex_measure_le_lem_2428 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ}
    (l : h * p ^ j β ≤ d β + c * p ^ j β) : (h : ℝ) ≤ IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D + c :=
  le_of_mul_le_mul_right (by rw [add_mul, convex_measure_eq_lem_918]; exact_mod_cast l)
    (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)

omit [Fintype B] [DecidableEq B] in
private theorem convex_measure_prop_lem_1254 (P : ConvexMeasureNs1122) {D s : ℕ} (hs : s ≤ p ^ D) {ω : ConvexMeasureSitesNs B} {β : B} {h : ℕ}
    {d : B → ℕ} (e : CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - IsConvexMeasureLePred102 p j D d β| ≤ 2 := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le
  have witt_subspace_eq_lem_336 : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ p1
  have mvpolyPolyDef_950 : (1 : ℝ) ≤ (p : ℝ) ^ j β := one_le_pow₀ p1
  have hs' : (s : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have sqrtNormIntegralDef : (d β : ℝ) ≤ h * (p : ℝ) ^ j β + s := by exact_mod_cast l.2
  have a := abs_lt.1 (abs_lt_lem_300 P D e)
  have mvpoly_poly_eq_lem_1986 : (h : ℝ) ≤ IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D := by
    simpa using convex_measure_le_lem_2428 (c := 0) D (by simpa using l.1)
  have polynomial_rings_eq_lem_4406 : IsConvexMeasureLePred102 p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := le_of_mul_le_mul_right
    (by rw [convex_measure_eq_lem_918, add_mul]; nlinarith) (by linarith)
  rw [abs_le]; constructor <;> nlinarith

namespace ConvexMeasureModNs
variable {M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {c s : ℕ} {w : CoreArithmeticNs106 M j c} {η : ℝ} (g : ConvexMeasureModNs w s η)
omit [Fintype B] in
private theorem mono : Monotone g.lift := fun S T h => by
  rw [← inf_eq_left.2 h, g.lift_inf]; exact inf_le_right

omit [Fintype B] in
private theorem convex_measure_eq_lem_102 : g.lift ⊥ = ⊥ :=
  CoreArithmeticExtendNs4.convex_measure_le_lem_4276 ((g.log_le_lem_776 ⊥).trans (by rw [convex_measure_eq_zero_lem_754, mul_zero]))
end ConvexMeasureModNs

private theorem CoreArithmeticNs1034.convex_measure_le_lem_868 (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) : X.mvpoly_poly_eq_lem_4 P ⊤ = ⊤ :=
  top_unique ((MatrixLinearPolyNs4.matrix_linear_eq_lem_10688 _).symm.trans_le ((convexMeasureDef_906 _ Unit).mono le_top))

private theorem CoreArithmeticNs1034.convex_measure_le_lem_1652 (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) (S : Ω.Sub Unit) : matrixLinearDef_900 (X.mvpoly_poly_eq_lem_4 P S) ≤ 1 := by
  have t : matrixLinearDef_900 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.prop_fld_1436, ← convex_measure_eq_lem_1920, X.C.measurable_eq_fld_4 _ .univ, X.law, convexMeasureDef_662]; simp
  refine (MatrixLinearPolyNs4.tensor_liouville_eq_lem_782 _ S).trans_le ?_
  linarith [tendsto_mono_exists_lem_2.monotone (le_top : S ⊓ X.M P ≤ ⊤),
    tendsto_mono_exists_lem_2.monotone (bot_le : ⊥ ≤ S ⊓ X.CoreArithmeticNs98 P), convex_measure_eq_zero_lem_754 (M := Ω) (ι := Unit)]

private theorem abs_sum_exists_lem_4 (T : Finset B) (ω : ConvexMeasureSitesNs B) : matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, polynomial_rings_prop_of_mvpoly_poly_lem_412, apply_ite, ite_mul, Finset.sum_ite_mem]

section Mod
variable {X : CoreArithmeticNs1034 p Ω j κ} {P : ConvexMeasureNs1122} {D c s : ℕ} {η : ℝ} {w : CoreArithmeticNs106 (X.CoreArithmeticNs1920 P) j (c + 1)}
  (g : ConvexMeasureModNs w s η) (hw : ∀ H : Set (B → ℕ),
    w.G.core_arithmetic_prop_lem_12 H = X.mvpoly_poly_eq_lem_4 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_abs_le_lem_4 (d : B → ℕ) :
    MeasurableSet (P.PolynomialRingsNs1660 ∩ {ω : ConvexMeasureSitesNs B | ∀ β, |P.y ω β - IsConvexMeasureLePred102 p j D d β| ≤ 2}) :=
  (CoreArithmeticNs1034.measurable_disjoint_iff_lem_4 P).inter (by unfold ConvexMeasureNs1122.y; measurability)

include hw
private theorem convex_measure_le_of_measurable_lem_40 {H : Set (B → ℕ)} {F : Set (ConvexMeasureSitesNs B)} (hF : MeasurableSet F)
    (h : CoreArithmeticNs1034.convex_measure_eq_lem_120 p P D H ∩ P.PolynomialRingsNs1660 ⊆ F) : w.G.core_arithmetic_prop_lem_12 H ≤ X.mvpoly_poly_eq_lem_4 P (X.C.cell F) :=
  (hw H).trans_le (X.convex_measure_le_of_measurable_lem_54 P (CoreArithmeticNs1034.measurable_eq_lem_144 P D H) hF h)

private theorem abs_le_lem_954 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.core_arithmetic_prop_lem_12 {d} ≤
      g.lift (X.mvpoly_poly_eq_lem_4 P (X.C.cell (P.PolynomialRingsNs1660 ∩ {ω | ∀ β, |P.y ω β - IsConvexMeasureLePred102 p j D d β| ≤ 2}))) :=
  (g.abs_le_lem_1434 d).trans (g.mono (convex_measure_le_of_measurable_lem_40 hw (measurable_abs_le_lem_4 d)
    fun _ ⟨⟨_, l, e⟩, r⟩ => ⟨r, fun β => convex_measure_prop_lem_1254 P hs (e β) (l β)⟩))

private theorem abs_exists_of_measurable_lem_4 (hs : s ≤ p ^ D) (E : Set (ConvexMeasureSitesNs B)) (hE : MeasurableSet E) :
    g.lift (X.mvpoly_poly_eq_lem_4 P (X.C.cell E)) ≤
      g.a.G.core_arithmetic_prop_lem_12 {d | ∃ ω ∈ E ∩ P.PolynomialRingsNs1660, ∀ β, |P.y ω β - IsConvexMeasureLePred102 p j D d β| ≤ 2} := by
  refine (g.mono ?_).trans
    ((g.abs_exists_lem_216 {h | ∃ ω ∈ E ∩ P.PolynomialRingsNs1660, ∀ β, CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β}).trans
      (g.a.G.matrix_linear_eq_zero_lem_30 fun d ⟨h, ⟨ω, m, e⟩, l⟩ _ =>
        ⟨ω, m, fun β => convex_measure_prop_lem_1254 P hs (e β) (l β)⟩))
  rw [hw]
  refine X.convex_measure_le_of_measurable_lem_54 P hE (CoreArithmeticNs1034.measurable_eq_lem_144 P D _) fun ω m => ?_
  obtain ⟨h, -, e⟩ := CoreArithmeticNs1034.convex_measure_le_lem_2276 P D m.2
  exact ⟨h, ⟨ω, m, e⟩, e⟩

private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    IsConvexMeasureLePred102 p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra hlt
  have : P.PolynomialRingsNs1660 ∩ {ω : ConvexMeasureSitesNs B | ∀ β, |P.y ω β - IsConvexMeasureLePred102 p j D d β| ≤ 2} = ∅ :=
    Set.subset_empty_iff.1 fun ω ⟨r, n⟩ => hlt <| by
      obtain ⟨⟨a1, a2⟩, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := And.intro (r.1 β) (r.2 β)
      obtain ⟨c1, c2⟩ := abs_le.1 (n β)
      unfold ConvexMeasureNs1122.y polynomial_rings_eq_lem_2610 at *; linarith
  refine hd (ConvexMeasureNs2020.core_arithmetic_iff_lem_976.1 (le_bot_iff.1 ?_))
  rw [← g.a.G.supp_eq_lem_60, ← MatrixLinearNs1280.core_arithmetic_prop_lem_12]
  refine (abs_le_lem_954 g hw hs d).trans_eq ?_
  rw [this, X.C.measurable_le_lem_26, show X.mvpoly_poly_eq_lem_4 P ⊥ = ⊥ from convex_measure_eq_lem_3434 _ _, g.convex_measure_eq_lem_102]

private theorem move (u : ConvexMeasureModNs2 X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.mvpoly_poly_eq_lem_4 P S).matrixLinearDef_58 (w.U ξ).1 = X.mvpoly_poly_eq_lem_4 P (S.matrixLinearDef_58 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ)
    (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - IsConvexMeasureLePred102 p j D d β)) :
    (g.a.G.core_arithmetic_prop_lem_12 {d}).matrixLinearDef_58 (coreArithmeticDef_584 g.a.T (WittSubspaceNs1048.wittDef_82 p (CoreArithmeticNs2718 p) z)) ≤
      g.lift (X.mvpoly_poly_eq_lem_4 P (X.Y z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 a)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rw [X.fix _ _ _ _ fun β => by simp [polynomial_rings_prop_of_mvpoly_poly_lem_412], X.matrix_lt_lem_96,
      Set.eq_univ_of_forall (s := {ω : ConvexMeasureSitesNs B | a ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_prop_of_mvpoly_poly_lem_412 ∅) 0 ω}) fun ω => by
        simpa [matrix_linear_prop_of_mvpoly_poly_lem_16, polynomial_rings_prop_of_mvpoly_poly_lem_412] using ha, X.C.prop_fld_1436, X.convex_measure_le_lem_868,
      g.lift_top]
    exact le_top
  have q : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  have matrixLinearDef_444 : MeasurableSet {ω : ConvexMeasureSitesNs B | a + c / (p : ℝ) ^ D ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 ω} :=
    measurableSet_le measurable_const (by unfold matrix_linear_prop_of_mvpoly_poly_lem_16; fun_prop)
  have incl : CoreArithmeticNs1034.convex_measure_eq_lem_120 p P D {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ∩ P.PolynomialRingsNs1660 ⊆
      P.CoreArithmeticNs918 ∩ {ω | a + c / (p : ℝ) ^ D ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 ω} := fun ω ⟨⟨h, l, e⟩, r⟩ => by
    refine ⟨fun β => ⟨(r.1 β).1, (r.2 β).1⟩, ?_⟩
    have hb : ∀ β, P.A + P.Δ - 3 - IsConvexMeasureLePred102 p j D d β + 2 ≤ (ω β).1 := fun β => by
      have h1 := (abs_lt.1 (abs_lt_lem_300 P D (e β))).2
      have h2 := convex_measure_le_lem_2428 D (l β)
      unfold ConvexMeasureNs1122.y at h1; push_cast at h2; nlinarith
    have s := Finset.sum_le_sum fun β (_ : β ∈ T) => hb β
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at s
    have : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
    have : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one q).2 (by linarith)
    rw [Set.mem_setOf_eq, abs_sum_exists_lem_4]; linarith
  refine (g.move _ d).trans (g.mono (((Sub.submodule_eq_lem_330 _).monotone_l
    (convex_measure_le_of_measurable_lem_40 hw ((CoreArithmeticNs1034.measurable_eq_lem_146 P).inter matrixLinearDef_444) incl)).trans ?_))
  rw [hU _ _ (X.convex_measure_le_of_measurable_lem_16 ((CoreArithmeticNs1034.measurable_eq_lem_146 P).inter matrixLinearDef_444) (CoreArithmeticNs1034.measurable_eq_lem_146 P) Set.inter_subset_left)]
  refine (convexMeasureDef_906 _ Unit).mono (((Sub.submodule_eq_lem_330 _).monotone_l ?_).trans
    ((u.pt z T _).trans_eq (by rw [add_sub_cancel_right])))
  rw [X.matrix_lt_lem_96]; exact X.convex_measure_le_of_measurable_lem_16 ((CoreArithmeticNs1034.measurable_eq_lem_146 P).inter matrixLinearDef_444) matrixLinearDef_444 Set.inter_subset_right
end Mod

theorem convex_measure_eventually_lem_60 (X : CoreArithmeticNs1034 p Ω j κ) {P : ConvexMeasureNs1122} (hP : P.ConvexMeasureSitesNs2 j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (ConvexMeasureModNs2 X D c) → Nonempty (TensorLiouvilleNs16 X P D) := by
  have h_ne_zero_hyp_52 : 0 < P.Δ := pos_of_mul_pos_right (by linarith [hP.matrix_linear_mem_of_mvpoly_poly_lem_134]) hP.ε_pos.le
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) :=
    mul_pos (pow_pos hP.ε_pos 2) (mul_pos hP.r_pos (pow_pos h_ne_zero_hyp_52 _))
  obtain ⟨s, hs⟩ := convex_measure_nonempty_lem_16 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop (max s (c + 2))] with D hD ⟨u⟩
  have hq : D < p ^ D := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hs' : s ≤ p ^ D := by omega
  obtain ⟨w, hw, hU⟩ := tensor_liouville_eq_lem_190 u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift := fun S => g.lift (X.mvpoly_poly_eq_lem_4 P S)
    mono := g.mono.comp (convexMeasureDef_906 _ Unit).mono
    lift_inf := fun S S' h => by
      rw [show X.mvpoly_poly_eq_lem_4 P (S ⊓ S') = X.mvpoly_poly_eq_lem_4 P S ⊓ X.mvpoly_poly_eq_lem_4 P S' from
        convex_measure_eq_lem_7474 (X.convex_measure_le_lem_2610 P) (by rw [Sub.matrix_mem_lem_262]; exact h), g.lift_inf]
    prop_fld_2162 := fun S => congrArg g.lift (MatrixLinearPolyNs4.matrix_linear_eq_lem_5164 _ S)
    lift_top := by simp only [X.convex_measure_le_lem_868, g.lift_top]
    prop_fld_1546 := fun S => (MatrixLinearPolyNs4.tensor_liouville_eq_lem_782 _ S).symm.trans_le (g.prop_fld_1546 _)
    log_le_lem_776 := fun S => (g.log_le_lem_776 _).trans (by
      rw [← MatrixLinearPolyNs4.tensor_liouville_eq_lem_782 (X.convex_measure_le_lem_2610 P) S]; nlinarith [X.convex_measure_le_lem_1652 P S])
    top := top g hw hs'
    abs_le_lem_954 := abs_le_lem_954 g hw hs'
    abs_exists_of_measurable_lem_4 := abs_exists_of_measurable_lem_4 g hw hs'
    move := move g hw u (by omega) hU }⟩

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
