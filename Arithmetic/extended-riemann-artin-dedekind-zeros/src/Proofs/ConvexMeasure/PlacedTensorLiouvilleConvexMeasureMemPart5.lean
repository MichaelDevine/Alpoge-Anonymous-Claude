module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleAbsMem34Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearNe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace MatrixLinearNs110
variable {A : MatrixLinearNs110} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem convex_measure_mem_lem_316 (A : MatrixLinearNs110) : (⊤ : A.M.Sub Unit) ∈ A.IsAbsExistsPred4 := A.toConvexMeasureNs210.convex_measure_mem_lem_316
theorem convex_measure_mem_lem_250 (A : MatrixLinearNs110) : (⊥ : A.M.Sub Unit) ∈ A.IsAbsExistsPred4 := A.toConvexMeasureNs210.convex_measure_mem_lem_250
theorem convex_measure_eq_lem_6330 {U : A.M.Sub Unit} (h : U ∈ A.IsAbsExistsPred4) : A.ConvexMeasureNs104 U := .gen h
theorem convex_measure_eq_lem_6724 : A.ConvexMeasureNs104 (⊥ : A.M.Sub ι) := .bot ι
theorem convex_measure_eq_lem_3958 : A.ConvexMeasureNs104 (⊤ : A.M.Sub ι) := .top ι
theorem convex_measure_eq_lem_690 {S S' : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) (h' : A.ConvexMeasureNs104 S') : A.ConvexMeasureNs104 (S ⊓ S') := h.inf h'
theorem convex_measure_eq_lem_6516 {S S' : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) (h' : A.ConvexMeasureNs104 S') : A.ConvexMeasureNs104 (S ⊔ S') := h.sup h'
theorem matrix_eq_lem_2464 (t : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) : A.ConvexMeasureNs104 (S.map t : A.M.Sub κ) :=
  h.map t
theorem matrix_eq_lem_860 (t : Matrix κ ι ℚ) {S : A.M.Sub κ} (h : A.ConvexMeasureNs104 S) :
    A.ConvexMeasureNs104 (S.tensorLiouvilleDef_10 t : A.M.Sub ι) :=
  h.comap t
theorem convex_measure_eq_of_matrix_lem_150 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) : A.ConvexMeasureNs104 (card_eq_lem_12 t S) :=
  h.inf (.comap _ (.bot _))
theorem convex_measure_eq_lem_7706 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.ConvexMeasureNs104 S) (h' : A.ConvexMeasureNs104 S') :
    A.ConvexMeasureNs104 (matrix_linear_prop_lem_1388 S S') :=
  h.convex_measure_eq_lem_4092 h'
theorem convex_measure_prop_lem_1702 {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.ConvexMeasureNs104 (S j)) :
    A.ConvexMeasureNs104 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S : A.M.Sub (ι × J)) := .coreArithmeticDef_34 h
theorem matrix_linear_eq_lem_3860 {J : Type} [Finite J] {S : J → A.M.Sub ι} (h : ∀ j, A.ConvexMeasureNs104 (S j)) :
    A.ConvexMeasureNs104 (⨅ j, S j) := by
  have := Fintype.ofFinite J; exact Finset.inf_univ_eq_iInf S ▸ .witt_subspace_eq_of_ideal_lem _ fun j _ => h j
theorem matrix_linear_prop_lem_1896 {U : ι → A.M.Sub Unit} (h : ∀ j, A.ConvexMeasureNs104 (U j)) : A.ConvexMeasureNs104 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) :=
  matrix_linear_eq_lem_3860 fun j => (h j).comap _
theorem convex_measure_mem_lem_258 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) : A.ConvexMeasureNs104 ((A.act.hom g).app ι S) :=
  h.arithmeticAction g
theorem convex_measure_prop_of_matrix_lem_42 {P : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop}
    (step : ∀ U ∈ A.IsAbsExistsPred4, P Unit U)
    (hsum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
      A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 S' →
      P ι S → P κ S' → P (ι ⊕ κ) (matrix_linear_prop_lem_1388 S S'))
    (h_step_hyp_4030 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι),
      A.ConvexMeasureNs104 S → P ι S → P κ (combinatoricsGraphDef_24 e S))
    (h_step_hyp_6472 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.ConvexMeasureNs104 S →
      Function.Injective g.mulVec → P ι S → P κ (IsAbsExistsPred156 g S))
    (h_eq_hyp_4572 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.ConvexMeasureNs104 S → P (ι ⊕ κ) S →
      P κ (flat S) ∧ P ι (core_arithmetic_eq_lem_20108 S))
    {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) : P ι S := by
  have hQ : CoreArithmeticNs3788 fun ι [Fintype ι] S => A.ConvexMeasureNs104 S ∧ P ι S :=
    ⟨⟨convex_measure_eq_lem_3958, step _ A.toConvexMeasureNs210.convex_measure_mem_lem_316⟩,
      fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a.convex_measure_eq_lem_4092 b, hsum _ _ a b p q⟩,
      fun e _ ⟨a, p⟩ => ⟨a.map _, h_step_hyp_4030 e _ a p⟩, fun g _ hg ⟨a, p⟩ => ⟨a.map _, h_step_hyp_6472 g _ a hg p⟩,
      fun ⟨a, p⟩ => ⟨a.comap _, (h_eq_hyp_4572 _ a p).1⟩, fun ⟨a, p⟩ => ⟨a.map _, (h_eq_hyp_4572 _ a p).2⟩⟩
  exact (hQ.core_arithmetic_prop_lem_34 (fun U hU => ⟨.gen hU, step U hU⟩) h).2
variable {y z : A.M.F}
theorem ConvexMeasureReductionNs2.matrix_linear_prop_lem_36 {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.ConvexMeasureNs104 S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.ConvexMeasureReductionNs2 y :=
      ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 fun a => by
  rcases h a with e | e | e <;> simp [e]),
  fun a => by rcases h a with e | e | e <;> simp_all [convex_measure_eq_lem_3958, convex_measure_eq_lem_6724]⟩
theorem ConvexMeasureReductionNs2.core_arithmetic_le_of_cont_lem (hz : A.ConvexMeasureReductionNs2 z)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.ConvexMeasureReductionNs2 y := ConvexMeasureReductionNs2.matrix_linear_prop_lem_36 hz.1 (Set.forall_mem_range.2 hz.2) h
theorem ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20 : A.ConvexMeasureReductionNs2 0 := ConvexMeasureReductionNs2.matrix_linear_prop_lem_36 Set.finite_empty (by simp) fun a => by
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]; split_ifs <;> simp
theorem ConvexMeasureReductionNs2.propIndicator {S : A.M.Sub Unit} (h : A.ConvexMeasureNs104 S) : A.ConvexMeasureReductionNs2 (FilteredRingGrading.propIndicator S) :=
  ConvexMeasureReductionNs2.matrix_linear_prop_lem_36 (Set.finite_singleton S) (by simpa) fun a => by
  rw [FilteredRingGrading.convex_measure_le_lem_1502]; aesop
theorem ConvexMeasureReductionNs2.smul (h : A.ConvexMeasureReductionNs2 y) (ξ : ℝ≥0) : A.ConvexMeasureReductionNs2 (ξ • y) := h.core_arithmetic_le_of_cont_lem fun a => by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, FilteredRingGrading.convex_measure_ne_zero_lem_168]; split_ifs <;> simp
  · exact .inr (.inr ⟨_, (FilteredRingGrading.convex_measure_eq_lem_7182 hξ y a).symm⟩)
theorem ConvexMeasureReductionNs2.convex_measure_eq_lem_126 (h : A.ConvexMeasureReductionNs2 y) (c : ℝ) : A.ConvexMeasureReductionNs2 (y.convex_measure_eq_lem_126 c) :=
  h.core_arithmetic_le_of_cont_lem fun a => .inr (.inr ⟨_, rfl⟩)
theorem ConvexMeasureReductionNs2.convex_measure_le_lem_8 (h : A.ConvexMeasureReductionNs2 y) (a : ℝ≥0) : A.ConvexMeasureReductionNs2 (y.convex_measure_le_lem_8 a) := h.core_arithmetic_le_of_cont_lem fun a => by
  rw [FilteredRingGrading.convex_measure_le_lem_2954]; aesop
theorem ConvexMeasureReductionNs2.convex_measure_prop_lem (h : A.ConvexMeasureReductionNs2 y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.ConvexMeasureReductionNs2 (y.convex_measure_prop_lem δ θ hδ) :=
  h.core_arithmetic_le_of_cont_lem fun a => .inr (.inr ⟨_, rfl⟩)
theorem ConvexMeasureReductionNs2.matrix_linear_eq_lem_120 (h : A.ConvexMeasureReductionNs2 y) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) : A.ConvexMeasureReductionNs2 (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) :=
  ⟨(h.1.image _).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => (h.2 a).arithmeticAction g⟩
theorem ConvexMeasureReductionNs2.box (h : A.ConvexMeasureReductionNs2 y) (h' : A.ConvexMeasureReductionNs2 z) : A.ConvexMeasureReductionNs2 (y ⊞₂ z) := ⟨FilteredRingGrading.convex_measure_finite_lem_4 h.1 h'.1,
  FilteredRingGrading.convex_measure_mem_lem_302 (fun _ => ConvexMeasureNs826.abs_mem_lem_34) (fun _ => ConvexMeasureNs826.abs_eq_lem_496) h.1 h'.1 h.2 h'.2⟩
theorem core_arithmetic_exists_lem_194 {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) :
    ∀ᶠ I : Finset CombinatoricsGraphNs16 in atTop, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F I) ι S := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact eventually_atTop.2 ⟨I, fun J matrix_eq_zero_lem_168 => .gen ⟨x, a, ⟨I, on⟩, on.convex_measure_eq_lem_60 matrix_eq_zero_lem_168, e⟩⟩
  | bot => exact .of_forall fun _ => .bot _
  | inf _ _ a b => exact (a.and b).mono fun _ c => c.1.inf c.2
  | sup _ _ a b => exact (a.and b).mono fun _ c => c.1.sup c.2
  | map t _ a => exact a.mono fun _ c => c.map t
  | comap t _ a => exact a.mono fun _ c => c.comap t
theorem ConvexMeasureReductionNs2.convex_measure_exists_lem_58 (h : A.ConvexMeasureReductionNs2 y) :
    ∃ I : Finset CombinatoricsGraphNs16, ∀ I' ⊇ I, ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F I') Unit (y.step a) := by
  have key : ∀ U ∈ Set.range y.step, ∀ᶠ I in atTop, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F I) Unit U := by
    rintro _ ⟨a, rfl⟩; exact core_arithmetic_exists_lem_194 (h.2 a)
  obtain ⟨I, hI⟩ := eventually_atTop.1 (h.1.eventually_all.2 key)
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩
variable (P : Nat.Primes)
theorem convex_measure_eq_lem_2754 (y : A.M.F) (a : ℝ) : (A.primeDef_126 P y).step a = A.red P (y.step a) := rfl
theorem convex_measure_eq_lem_6320 (ξ : ℝ≥0) (y : A.M.F) : A.primeDef_126 P (ξ • y) = ξ • A.primeDef_126 P y :=
  FilteredRingGrading.convex_measure_eq_zero_lem_1044 _ _ _ ξ y
theorem convex_measure_eq_lem_7690 (y : A.M.F) (c : ℝ) : A.primeDef_126 P (y.convex_measure_eq_lem_126 c) = (A.primeDef_126 P y).convex_measure_eq_lem_126 c := rfl
theorem convex_measure_lt_lem_308 (y : A.M.F) (a : ℝ≥0) : A.primeDef_126 P (y.convex_measure_le_lem_8 a) = (A.primeDef_126 P y).convex_measure_le_lem_8 a :=
  FilteredRingGrading.convex_measure_eq_lem_3446 _ _ _ a y
theorem convex_measure_eq_lem_4056 (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.primeDef_126 P (y.convex_measure_prop_lem δ θ hδ) = (A.primeDef_126 P y).convex_measure_prop_lem δ θ hδ := rfl
theorem convex_measure_eq_lem_7158 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : A.M.F) :
    A.primeDef_126 P (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) = (A.res P).matrix_linear_eq_lem_120 g (A.primeDef_126 P y) :=
  FilteredRingGrading.ext (funext fun a => A.convex_measure_eq_zero_lem_36 P g Unit _)
theorem convex_measure_eq_lem_842 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) : A.primeDef_126 P (A.F x) = (A.res P).F x := A.witt_subspace_eq_of_prime_lem_82 P h
theorem convex_measure_eq_lem_192 (S : A.M.Sub Unit) : A.primeDef_126 P (FilteredRingGrading.propIndicator S) = FilteredRingGrading.propIndicator (A.red P S) :=
  FilteredRingGrading.convex_measure_eq_lem_568 _ _ _ S
theorem convex_measure_eq_lem_7070 (y : A.M.F) : (A.primeDef_126 P y).schemes_curves_eq_lem_2 = y.schemes_curves_eq_lem_2 := FilteredRingGrading.convex_measure_eq_lem_2496 _ _ _ y
theorem convex_measure_eq_lem_1674 (y : A.M.F) : (A.primeDef_126 P y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem := FilteredRingGrading.convex_measure_eq_lem_2214 _ _ _ y
theorem convex_measure_eq_lem_3584 (y : A.M.F) : norm_integral_eq_of_measurable_lem (A.primeDef_126 P y) = norm_integral_eq_of_measurable_lem y := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ y y).2
theorem convex_measure_le_lem_2554 : LipschitzWith 1 (A.primeDef_126 P) := FilteredRingGrading.convex_measure_eq_lem_5148 _ (A.convex_measure_eq_lem_6836 P) (A.witt_subspace_eq_of_prime_lem_12 P)
theorem convex_measure_le_lem_922 (y z : A.M.F) : tensorLiouvilleDef_126 y z ≤ tensorLiouvilleDef_126 (A.primeDef_126 P y) (A.primeDef_126 P z) :=
  (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ y z).1
theorem convex_measure_eq_lem_2164 {y : A.M.F} {R : ℕ} (h : ConvexMeasureNs2026.ConvexMeasureNs836 y R) : ConvexMeasureNs2026.ConvexMeasureNs836 (A.primeDef_126 P y) R :=
  ⟨fun a => congrArg (A.red P) (h.1 a), (congrArg (A.red P) h.2.1).trans (A.witt_subspace_eq_of_prime_lem_12 P),
  (congrArg (A.red P) h.2.2).trans (FilteredRingGrading.convex_measure_eq_lem_2476 _ (A.convex_measure_eq_lem_6836 P))⟩
end MatrixLinearNs110
end PlacedTensorLiouville
