import Proofs.WittSubspace.AllDegreesFormPair
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs786ConvexMeasureExistsPart2

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 NumberField PlacedTensorLiouville.Heights

structure ConvexMeasureReductionNs where
  F : Type
  [polynomialRingsDef_528 : Field F]
  [sum_exists_of_lin_indep_lem : NumberField F]
  A₀ : MatrixLinearNs110
  d₀ : ConvexMeasureNs62 A₀
  B : CoreArithmeticNs2482 A₀ F
  dg : MatrixStruct10 d₀ B
attribute [instance] ConvexMeasureReductionNs.polynomialRingsDef_528 ConvexMeasureReductionNs.sum_exists_of_lin_indep_lem

namespace ConvexMeasureReductionNs
variable (A : ConvexMeasureReductionNs)
abbrev toConvexMeasureNs210 : ConvexMeasureNs210 A.F := A.B.toConvexMeasureNs210
abbrev M : ConvexMeasureNs826.{0} A.F := A.B.toConvexMeasureNs210.M
abbrev arithmeticAction := A.B.toConvexMeasureNs210.act
abbrev CoreArithmeticNs16 : Type := 𝓞 A.F
abbrev CoreArithmeticInjNs2 : Type := Pair A.F
def dim : ℝ := Module.finrank ℚ A.F
abbrev tensor_liouville_le_lem_2 (P : A.CoreArithmeticInjNs2) := A.A₀.res P.1
abbrev zmodZmodDef (P : A.CoreArithmeticInjNs2) : A.M.Sub Unit →o (A.tensor_liouville_le_lem_2 P).M.Sub Unit := A.B.red P
abbrev primeDef_126 (P : A.CoreArithmeticInjNs2) (y : A.M.F) : (A.tensor_liouville_le_lem_2 P).M.F := A.B.primeDef_126 P y
abbrev mvpoly_poly_coeff_ne_zero_lem (q : Nat.Primes) : Place (A.M.Sub Unit) := A.B.pl q
abbrev X (q : Nat.Primes) := A.B.X q
abbrev ConvexMeasureNs104 (S : A.M.Sub Unit) : Prop := A.B.toConvexMeasureNs210.ConvexMeasureNs104 S
def ConvexMeasureReductionNs2 (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.ConvexMeasureNs104 (y.step a)
abbrev convexMeasureDef_344 (g : SchemesCurvesNs400) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.arithmeticAction.hom g).app Unit T
def deg_ne_lem (S : A.M.Sub Unit) : ℝ := A.dg.deg S
def D (y : A.M.F) : ℝ := -∫ a, A.deg_ne_lem (y.step a)
def MatrixLinearNs1182 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := A.deg_ne_lem T + Real.log q * A.B.primePrimeDef_26 q T n
def logPrimeDef_12 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := A.D y - Real.log q * (A.mvpoly_poly_coeff_ne_zero_lem q).b y n

theorem mass_2 : A.M.mass_2 = 1 := A.B.mass
theorem finrank_le_lem_336 : 1 ≤ A.dim := Nat.one_le_cast.2 Module.finrank_pos
theorem convex_measure_eq_lem_6836 (P : A.CoreArithmeticInjNs2) (S : A.M.Sub Unit) : ConvexMeasureNs826.matrixLinearDef_900 (M := (A.tensor_liouville_le_lem_2 P).M) (A.zmodZmodDef P S) = ConvexMeasureNs826.matrixLinearDef_900 S := A.B.convex_measure_eq_lem_6836 P S
theorem witt_subspace_eq_of_prime_lem_12 (P : A.CoreArithmeticInjNs2) : A.zmodZmodDef P ⊤ = ⊤ := A.B.witt_subspace_eq_of_prime_lem_12 P
theorem convex_measure_eq_zero_lem_36 (P : A.CoreArithmeticInjNs2) (g : SchemesCurvesNs400) (S : A.M.Sub Unit) : A.zmodZmodDef P (A.convexMeasureDef_344 g S) = ((A.tensor_liouville_le_lem_2 P).act.hom g).app Unit (A.zmodZmodDef P S) :=
  A.B.convex_measure_eq_zero_lem_36 P g Unit S
theorem matrix_log_prime_eq_zero_lem : A.deg_ne_lem ⊤ = 0 := by
  rw [deg_ne_lem, ← A.B.ext_top, A.dg.prop_fld_1498 _ MatrixLinearNs110.convex_measure_eq_lem_3958, A.d₀.matrix_log_prime_eq_zero_lem]
theorem matrix_linear_eq_zero_lem_1686 : A.deg_ne_lem ⊥ = 0 := by
  rw [deg_ne_lem, ← FilteredRingGrading.convex_measure_eq_lem_2476 (L' := A.M.Sub Unit) A.B.ext A.B.prop_fld_578, A.dg.prop_fld_1498 _ MatrixLinearNs110.convex_measure_eq_lem_6724, A.d₀.matrix_linear_eq_zero_lem_1686]
theorem sum_le_lem_244 {S : A.M.Sub Unit} (h : A.ConvexMeasureNs104 S) : A.deg_ne_lem S ≤ 0 := A.dg.nonpos S h
theorem convex_measure_eq_lem_1986 (g : SchemesCurvesNs400) {S : A.M.Sub Unit} (h : A.ConvexMeasureNs104 S) : A.deg_ne_lem (A.convexMeasureDef_344 g S) = A.deg_ne_lem S := A.dg.act g S h
theorem witt_subspace_eq_lem_2598 (ℓ) (g : SchemesCurvesNs400) (n : A.X ℓ) :
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).convex_measure_eq_lem_7024 (g • n) = (A.mvpoly_poly_coeff_ne_zero_lem ℓ).convex_measure_eq_lem_7024 n ∧ g • (Chain2.o : A.X ℓ) = Chain2.o :=
  ⟨(A.B.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).convex_measure_eq_lem_7024 g n.pt.2, (A.B.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).convex_measure_eq_lem_6376 g⟩
private theorem witt_subspace_eq_lem_2392 (ℓ) (g : SchemesCurvesNs400) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).val_fld_6074 (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) = (A.B.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).convexMeasureDef_598 g ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).val_fld_6074 y) := by
  have hy' : (Set.range (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).step).Finite :=
    (hy.image ((A.arithmeticAction.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).IsPolynomialRingsExistsPred102 S ∈ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.C Unit := fun S => ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).pure S).1
  refine Chain2.ext (Subtype.ext ((A.B.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).convex_measure_eq_lem_6054 g (fun β => (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.submodule_lt_lem_10 _ _ (hC _))
    ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.prop_fld_1106 _ ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).val_fld_6074 y).pt.2) ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.prop_fld_1106 _ ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).val_fld_6074 _).pt.2) ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).prop_fld_572 y hy) ?_))
  simp only [(A.B.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).tensorPower g _ _ (hC _)]
  simpa only [← A.B.prop_fld_2220, A.B.prop_fld_916, ConvexMeasureNs210.convex_measure_eq_lem_2926] using (A.mvpoly_poly_coeff_ne_zero_lem ℓ).prop_fld_572 _ hy'
theorem convex_measure_eq_lem_3856 (ℓ) (g : SchemesCurvesNs400) (y z : A.M.F) (n : A.X ℓ) :
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).nu_2 (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) = g • (A.mvpoly_poly_coeff_ne_zero_lem ℓ).nu_2 y ∧
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).b (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g z) (g • n) = (A.mvpoly_poly_coeff_ne_zero_lem ℓ).b z n := by
  have key := (A.mvpoly_poly_coeff_ne_zero_lem ℓ).convex_measure_eq_of_cont_lem_46 _ ((A.B.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).convex_measure_eq_lem_5640 g) (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g)
    (A.toConvexMeasureNs210.convex_measure_eq_lem_2734 g).continuous (A.toConvexMeasureNs210.convex_measure_eq_lem_4068 g)
    (fun y => by rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, A.toConvexMeasureNs210.convex_measure_eq_lem_6816, A.toConvexMeasureNs210.convex_measure_eq_lem_1200])
    fun _ hy => A.witt_subspace_eq_lem_2392 ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩

variable {A}
theorem convex_measure_eq_lem_6724 : A.ConvexMeasureNs104 ⊥ := CoreArithmeticNs170.ConvexMeasureNs104.bot Unit
theorem convex_measure_eq_lem_3958 : A.ConvexMeasureNs104 ⊤ := CoreArithmeticNs170.ConvexMeasureNs104.top Unit
theorem convex_measure_eq_lem_690 {S S' : A.M.Sub Unit} (h : A.ConvexMeasureNs104 S) (h' : A.ConvexMeasureNs104 S') : A.ConvexMeasureNs104 (S ⊓ S') := CoreArithmeticNs170.ConvexMeasureNs104.inf h h'
theorem convex_measure_eq_lem_6516 {S S' : A.M.Sub Unit} (h : A.ConvexMeasureNs104 S) (h' : A.ConvexMeasureNs104 S') : A.ConvexMeasureNs104 (S ⊔ S') := CoreArithmeticNs170.ConvexMeasureNs104.sup h h'
theorem convex_measure_mem_lem_258 (g : SchemesCurvesNs400) {S : A.M.Sub Unit} (h : A.ConvexMeasureNs104 S) : A.ConvexMeasureNs104 (A.convexMeasureDef_344 g S) := h.arithmeticAction g
variable {y z : A.M.F} {δ : ℝ}
theorem ConvexMeasureReductionNs2.matrix_linear_prop_lem_36 {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.ConvexMeasureNs104 S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.ConvexMeasureReductionNs2 y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ convex_measure_eq_lem_3958, e ▸ convex_measure_eq_lem_6724, hs _ e]
theorem ConvexMeasureReductionNs2.core_arithmetic_le_of_cont_lem (hz : A.ConvexMeasureReductionNs2 z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.ConvexMeasureReductionNs2 y :=
  ConvexMeasureReductionNs2.matrix_linear_prop_lem_36 hz.1 (Set.forall_mem_range.2 hz.2) h
theorem ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20 : A.ConvexMeasureReductionNs2 0 :=
  ConvexMeasureReductionNs2.matrix_linear_prop_lem_36 Set.finite_empty (by simp) fun a => by rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]; split_ifs <;> simp
theorem ConvexMeasureReductionNs2.propIndicator {S : A.M.Sub Unit} (h : A.ConvexMeasureNs104 S) : A.ConvexMeasureReductionNs2 (FilteredRingGrading.propIndicator S) :=
  ConvexMeasureReductionNs2.matrix_linear_prop_lem_36 (Set.finite_singleton S) (by simpa using h) fun a => by rw [FilteredRingGrading.convex_measure_le_lem_1502]; split_ifs <;> simp
theorem ConvexMeasureReductionNs2.smul (h : A.ConvexMeasureReductionNs2 y) (ξ : ℝ≥0) : A.ConvexMeasureReductionNs2 (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [CoreArithmeticNs3666.zero_smul']; exact ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20
  · exact h.core_arithmetic_le_of_cont_lem fun a => .inr (.inr ⟨_, (FilteredRingGrading.convex_measure_eq_lem_7182 hξ y a).symm⟩)
theorem ConvexMeasureReductionNs2.convex_measure_eq_lem_126 (h : A.ConvexMeasureReductionNs2 y) (c : ℝ) : A.ConvexMeasureReductionNs2 (y.convex_measure_eq_lem_126 c) :=
  h.core_arithmetic_le_of_cont_lem fun _ => .inr (.inr ⟨_, rfl⟩)
theorem ConvexMeasureReductionNs2.convex_measure_le_lem_8 (h : A.ConvexMeasureReductionNs2 y) (a : ℝ≥0) : A.ConvexMeasureReductionNs2 (y.convex_measure_le_lem_8 a) :=
  h.core_arithmetic_le_of_cont_lem fun b => by rw [FilteredRingGrading.convex_measure_le_lem_2954]; split_ifs <;> simp
theorem ConvexMeasureReductionNs2.convex_measure_prop_lem (h : A.ConvexMeasureReductionNs2 y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.ConvexMeasureReductionNs2 (y.convex_measure_prop_lem δ θ hδ) :=
  h.core_arithmetic_le_of_cont_lem fun _ => .inr (.inr ⟨_, rfl⟩)
theorem ConvexMeasureReductionNs2.matrix_linear_eq_lem_120 (h : A.ConvexMeasureReductionNs2 y) (g : SchemesCurvesNs400) : A.ConvexMeasureReductionNs2 (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) :=
  ⟨(h.1.image ((A.arithmeticAction.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => convex_measure_mem_lem_258 g (h.2 a)⟩
theorem ConvexMeasureReductionNs2.box (h : A.ConvexMeasureReductionNs2 y) (h' : A.ConvexMeasureReductionNs2 z) : A.ConvexMeasureReductionNs2 (y ⊞₂ z) :=
  ⟨FilteredRingGrading.convex_measure_finite_lem_4 h.1 h'.1, FilteredRingGrading.convex_measure_mem_lem_302 (𝒟 := {S | A.ConvexMeasureNs104 S}) (fun _ => ConvexMeasureNs826.abs_mem_lem_34)
    (fun _ => ConvexMeasureNs826.abs_eq_lem_496) h.1 h'.1 h.2 h'.2⟩

section Reduction
variable (P : A.CoreArithmeticInjNs2)
theorem convex_measure_eq_lem_2754 (y : A.M.F) (a : ℝ) : (A.primeDef_126 P y).step a = A.zmodZmodDef P (y.step a) := rfl
theorem convex_measure_eq_lem_6320 (ξ : ℝ≥0) (y : A.M.F) : A.primeDef_126 P (ξ • y) = ξ • A.primeDef_126 P y := FilteredRingGrading.convex_measure_eq_zero_lem_1044 _ _ _ ξ y
theorem convex_measure_eq_lem_7690 (y : A.M.F) (c : ℝ) : A.primeDef_126 P (y.convex_measure_eq_lem_126 c) = (A.primeDef_126 P y).convex_measure_eq_lem_126 c := rfl
theorem convex_measure_lt_lem_308 (y : A.M.F) (a : ℝ≥0) : A.primeDef_126 P (y.convex_measure_le_lem_8 a) = (A.primeDef_126 P y).convex_measure_le_lem_8 a :=
  FilteredRingGrading.convex_measure_eq_lem_3446 _ _ _ a y
theorem convex_measure_eq_lem_4056 (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.primeDef_126 P (y.convex_measure_prop_lem δ θ hδ) = (A.primeDef_126 P y).convex_measure_prop_lem δ θ hδ := rfl
theorem convex_measure_eq_lem_7158 (g : SchemesCurvesNs400) (y : A.M.F) : A.primeDef_126 P (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) = (A.tensor_liouville_le_lem_2 P).matrix_linear_eq_lem_120 g (A.primeDef_126 P y) :=
  FilteredRingGrading.ext (funext fun a => A.convex_measure_eq_zero_lem_36 P g (y.step a))
theorem convex_measure_eq_lem_192 (S : A.M.Sub Unit) : A.primeDef_126 P (FilteredRingGrading.propIndicator S) = FilteredRingGrading.propIndicator (A.zmodZmodDef P S) := FilteredRingGrading.convex_measure_eq_lem_568 _ _ _ S
theorem convex_measure_eq_lem_7070 (y : A.M.F) : (A.primeDef_126 P y).schemes_curves_eq_lem_2 = y.schemes_curves_eq_lem_2 := FilteredRingGrading.convex_measure_eq_lem_2496 _ _ _ y
theorem convex_measure_eq_lem_1674 (y : A.M.F) : (A.primeDef_126 P y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem := FilteredRingGrading.convex_measure_eq_lem_2214 _ _ _ y
theorem convex_measure_eq_lem_3584 (y : A.M.F) : norm_integral_eq_of_measurable_lem (A.primeDef_126 P y) = norm_integral_eq_of_measurable_lem y := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ y y).2
theorem convex_measure_le_lem_2554 : LipschitzWith 1 (A.primeDef_126 P) := FilteredRingGrading.convex_measure_eq_lem_5148 _ (A.convex_measure_eq_lem_6836 P) (A.witt_subspace_eq_of_prime_lem_12 P)
theorem convex_measure_le_lem_922 (y z : A.M.F) : tensorLiouvilleDef_126 y z ≤ tensorLiouvilleDef_126 (A.primeDef_126 P y) (A.primeDef_126 P z) := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ y z).1
theorem convex_measure_eq_lem_2164 {y : A.M.F} {R : ℕ} (h : ConvexMeasureNs2026.ConvexMeasureNs836 y R) : ConvexMeasureNs2026.ConvexMeasureNs836 (A.primeDef_126 P y) R :=
  ⟨fun a => congrArg (A.zmodZmodDef P) (h.1 a), (congrArg (A.zmodZmodDef P) h.2.1).trans (A.witt_subspace_eq_of_prime_lem_12 P),
    (congrArg (A.zmodZmodDef P) h.2.2).trans (FilteredRingGrading.convex_measure_eq_lem_2476 _ (A.convex_measure_eq_lem_6836 P))⟩


theorem integrable_eq_lem_74 (y : A.A₀.M.F) : A.primeDef_126 P (A.B.prodDef_38 y) = A.A₀.primeDef_126 P.1 y := FilteredRingGrading.ext (funext fun _ => A.B.prop_fld_58 P _)
end Reduction

section Height
variable (A)
variable {y z : A.M.F}
theorem integrable_le_lem_16 (h : A.ConvexMeasureReductionNs2 y) : Integrable fun a => A.deg_ne_lem (y.step a) :=
  FilteredRingGrading.integrable_eq_lem_136 h.1 A.deg_ne_lem A.matrix_linear_eq_zero_lem_1686 A.matrix_log_prime_eq_zero_lem
theorem convex_measure_eq_zero_lem_348 (h : A.ConvexMeasureReductionNs2 y) : 0 ≤ A.D y :=
  neg_nonneg.2 (integral_nonpos fun a => A.dg.nonpos _ (h.2 a))
theorem witt_subspace_eq_lem_1384 : A.D 0 = 0 := by
  simp only [D, FilteredRingGrading.convex_measure_ne_zero_lem_168, apply_ite A.deg_ne_lem, A.matrix_log_prime_eq_zero_lem, A.matrix_linear_eq_zero_lem_1686, ite_self, integral_zero, neg_zero]
theorem convex_measure_eq_lem_822 {S : A.M.Sub Unit} : A.D (FilteredRingGrading.propIndicator S) = -A.deg_ne_lem S := by
  have e : (fun a => A.deg_ne_lem ((FilteredRingGrading.propIndicator S).step a)) = (Set.Ioc 0 1).indicator fun _ => A.deg_ne_lem S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [FilteredRingGrading.convex_measure_le_lem_3596 S h₀, A.matrix_log_prime_eq_zero_lem, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [FilteredRingGrading.convex_measure_lt_lem_182 S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [FilteredRingGrading.convex_measure_eq_lem_5914 S h₁, A.matrix_linear_eq_zero_lem_1686, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem convex_measure_eq_lem_2552 (g : SchemesCurvesNs400) (h : A.ConvexMeasureReductionNs2 y) : A.D (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) = A.D y := by
  simp only [D, deg_ne_lem, ConvexMeasureNs210.convex_measure_eq_lem_2926, A.dg.act g _ (h.2 _)]
theorem convex_measure_eq_lem_1554 (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : A.D ((ξ • y).convex_measure_eq_lem_126 c) = ξ * A.D y := by
  have shift : A.D ((ξ • y).convex_measure_eq_lem_126 c) = A.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.deg_ne_lem ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [CoreArithmeticNs3666.zero_smul', A.witt_subspace_eq_lem_1384, NNReal.coe_zero, zero_mul]
  · simp only [D, FilteredRingGrading.convex_measure_eq_lem_7182 hξ]
    rw [Measure.integral_comp_div fun a => A.deg_ne_lem (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem convex_measure_exists_lem_156 (h : A.ConvexMeasureReductionNs2 y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, A.D (y.convex_measure_prop_lem δ θ hδ) ≤ A.D y := by
  simpa only [D, integral_neg] using FilteredRingGrading.integral_exists_lem_4 h.1 hδ (fun S => -A.deg_ne_lem S) (by rw [A.matrix_linear_eq_zero_lem_1686, neg_zero])
    (by rw [A.matrix_log_prime_eq_zero_lem, neg_zero]) fun a => neg_nonneg.2 (A.dg.nonpos _ (h.2 a))
theorem convex_measure_eventually_lem_166 (h : A.ConvexMeasureReductionNs2 y) (a : ℝ≥0) : A.D (y.convex_measure_le_lem_8 a) ≤ A.D y := by
  refine neg_le_neg (integral_mono (A.integrable_le_lem_16 h) (A.integrable_le_lem_16 (h.convex_measure_le_lem_8 a)) fun b => ?_)
  simp only [FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.matrix_log_prime_eq_zero_lem.symm
  · exact le_rfl
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.matrix_linear_eq_zero_lem_1686.symm
theorem convex_measure_exists_lem_334 (y : A.M.F) (c : ℝ) : A.D (y.convex_measure_eq_lem_126 c) = A.D y :=
  congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.deg_ne_lem (y.step a)) c)
theorem convex_measure_exists_lem_386 (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) {r : ℝ} (hy : y.ConvexMeasureNs78 r) (t : ℝ≥0) :
    ∃ y', A.ConvexMeasureReductionNs2 y' ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ A.D y' ≤ t * A.D y ∧ dist y' (t • y) ≤ 2 := by
  have mass : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass_2
  obtain ⟨θ, hθ, hD⟩ := A.convex_measure_exists_lem_156 (polynomial_rings_eq_lem_7266.smul t) one_pos
  refine ⟨((t • y).convex_measure_prop_lem 1 θ one_pos).convex_measure_eq_lem_126 (-θ), ((polynomial_rings_eq_lem_7266.smul t).convex_measure_prop_lem θ one_pos).convex_measure_eq_lem_126 _,
    CoreArithmeticNs1618.convex_measure_prop_lem_1732 (hy.smul t) hθ, ?_, ?_⟩
  · rw [convex_measure_exists_lem_334, ← A.convex_measure_eq_lem_1554 t 0 y, FilteredRingGrading.convex_measure_eq_lem_2798]
    exact hD
  · have shift := FilteredRingGrading.sqrt_abs_le_lem_10 mass ((t • y).convex_measure_prop_lem 1 θ one_pos) (-θ)
    have round := FilteredRingGrading.convex_measure_le_lem_3330 (θ := θ) one_pos (t • y)
    rw [mass, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).convex_measure_prop_lem 1 θ one_pos).convex_measure_eq_lem_126 (-θ)) ((t • y).convex_measure_prop_lem 1 θ one_pos) (t • y), hθ.2]
end Height
end ConvexMeasureReductionNs

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
