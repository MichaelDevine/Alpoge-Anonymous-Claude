module

public import Proofs.WittSubspace.MatrixLinearNs1650WittSubspaceEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureNs2114Part2
import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearEqPart3
import Proofs.MatrixLinear.MatrixLinearNs2354SubmoduleSuppEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs2146ConvexMeasureMeasurablePart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

section Modules
variable {p m : ℕ}
abbrev coreArithmeticDef_62 (v : IsSubmoduleIffPred42 p m) : CoreArithmeticNs3798 p m := Submodule.span _ {v}
def suppAbsDef (p m : ℕ) (k : ℕ →₀ ℤ) (c : ℤ) : CoreArithmeticNs3798 p m := Finsupp.supported _ _ {l | k l = c}
def MatrixLinearNs614 (g : MatrixLinearNs806 p m) (k k' : ℕ →₀ ℤ) : Prop := ∀ c, matrix_linear_eq_lem_120 g (suppAbsDef p m k c) = suppAbsDef p m k' c
def WittSubspaceNs908 (k : ℕ →₀ ℤ) (N : CoreArithmeticNs3798 p m) : Prop := N = ⨆ c, N ⊓ suppAbsDef p m k c
def zmodDef_188 (a : ℕ) (u : IsSubmoduleIffPred42 p m) : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m :=
  LinearMap.id + (Finsupp.lapply a).smulRight (u.erase a)
theorem matrix_linear_eq_lem_13614 (a : ℕ) (u v : IsSubmoduleIffPred42 p m) : zmodDef_188 a u v = v + v a • u.erase a := rfl
theorem matrix_linear_eq_lem_6832 (a : ℕ) (u v : IsSubmoduleIffPred42 p m) : zmodDef_188 a (-u) (zmodDef_188 a u v) = v := by
  simp [matrix_linear_eq_lem_13614, Finsupp.erase_neg]
def convexMeasureDef_476 (a : ℕ) (u : IsSubmoduleIffPred42 p m) : MatrixLinearNs806 p m :=
  ⟨{ zmodDef_188 a u with
      invFun := zmodDef_188 a (-u), left_inv := matrix_linear_eq_lem_6832 a u,
      right_inv := fun v => by simpa using matrix_linear_eq_lem_6832 a (-u) v },
    (eventually_gt_atTop a).mono fun l hl => by
      change zmodDef_188 a u _ = _
      simp [matrix_linear_eq_lem_13614, Finsupp.single_eq_of_ne hl.ne]⟩
theorem matrix_linear_eq_lem_12624 (a : ℕ) (u v : IsSubmoduleIffPred42 p m) : (convexMeasureDef_476 a u).1 v = v + v a • u.erase a := rfl
theorem matrix_linear_eq_lem_618 (a : ℕ) (u u' : IsSubmoduleIffPred42 p m) : convexMeasureDef_476 a (u + u') = convexMeasureDef_476 a u * convexMeasureDef_476 a u' :=
  Subtype.ext <| LinearEquiv.ext fun v => by
    simp [matrix_linear_eq_lem_12624, Finsupp.erase_add, smul_add]; abel
theorem matrix_linear_eq_lem_3310 (a : ℕ) : convexMeasureDef_476 a (0 : IsSubmoduleIffPred42 p m) = 1 :=
  Subtype.ext <| LinearEquiv.ext fun v => by simp [matrix_linear_eq_lem_12624]
theorem zmod_iff_lem_72 {a : ℕ} {v : IsSubmoduleIffPred42 p m} : v ∈ hyp (1 : MatrixLinearNs806 p m) a ↔ v a = 0 :=
  MatrixLinearNs2354.supp_iff_lem_42
def matrix_linear_iff_of_submodule_lem_24 (a : ℕ) : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m :=
  LinearMap.id - (Finsupp.lsingle a).comp (Finsupp.lapply a)
def absDef_232 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : CoreArithmeticNs3798 p m :=
  coreArithmeticDef_62 (p ^ i • (convexMeasureDef_40 a + s • convexMeasureDef_40 b)) ⊔ coreArithmeticDef_62 (p ^ (i + 1) • convexMeasureDef_40 b)
end Modules

variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}

namespace MatrixLinearNs850
def a : MatrixLinearNs806 p m →* ConvexMeasureLatticeNs (Ω.Sub Unit) := convexMeasureDef_806 X.act
theorem matrix_linear_eq_lem_3236 (g : MatrixLinearNs806 p m) {N : CoreArithmeticNs3798 p m} (h : MatrixLinearNs1468 N) : X.a g • X.ζ N = X.ζ (matrix_linear_eq_lem_120 g N) :=
  X.zmod_eq_lem_226 g N h
def coreArithmeticDef_2050 (g : MatrixLinearNs806 p m) (N : ConvexMeasureCellNs8 Ω) : ConvexMeasureCellNs8 Ω := N.map (X.act.convex_measure_eq_lem_6806 g)
theorem matrix_linear_eq_lem_6324 (g : MatrixLinearNs806 p m) (N : ConvexMeasureCellNs8 Ω) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) :
    X.a g * convexMeasureDef_274 (N.tor p D t) = convexMeasureDef_274 ((X.coreArithmeticDef_2050 g N).tor p D t) * X.a g :=
  (convex_measure_eq_lem_4934 _ g _).trans (congrArg (convexMeasureDef_274 · * X.a g) (Units.ext (N.convex_measure_eq_lem_1686 _ _)))
theorem matrix_linear_eq_lem_860 {g : MatrixLinearNs806 p m} {N : ConvexMeasureCellNs8 Ω} {y : ℕ → ι → Ω.F} (h : ConvexMeasureCellNs4 N p y) :
    ConvexMeasureCellNs4 (X.coreArithmeticDef_2050 g N) p fun D i => X.a g • y D i :=
  h.imp fun _ hc => hc.mono fun _ hD i => (ConvexMeasureCellNs8.WittSubspaceNs26.convex_measure_iff_lem_4 _).2 (hD i)
theorem matrix_linear_eq_lem_7534 {A A' : CoreArithmeticNs3798 p m} (hA : A.FG) (hA' : MatrixLinearNs1254 A') (h : IsCompl A A') :
    FilteredRingGrading.ConvexMeasureShiftNs (X.ζ A) (X.ζ A') :=
  X.witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_eq_lem_3368 (.inl hA) (.inr hA') h
def prod_mem_of_submodule_lem_12 {A A' : CoreArithmeticNs3798 p m} (hA : A.FG) (hA' : MatrixLinearNs1254 A') (h : IsCompl A A') : ConvexMeasureCellNs8 Ω :=
  ⟨_, _, X.matrix_linear_eq_lem_7534 hA hA' h⟩
theorem matrix_linear_prop_lem_1602 {A A' N : CoreArithmeticNs3798 p m} (hA : A.FG) (hA' : MatrixLinearNs1254 A') (h : IsCompl A A') (hN : MatrixLinearNs1468 N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : (X.prod_mem_of_submodule_lem_12 hA hA' h).WittSubspacePointsNs4 (X.ζ N) :=
  X.witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_prop_lem_2038 hA hA' h hN e
theorem witt_subspace_eq_lem_1744 {N N' : CoreArithmeticNs3798 p m} (h : MatrixLinearNs1468 N) (h' : MatrixLinearNs1468 N') (d : Disjoint N N') :
    X.ζ (N ⊔ N') = X.ζ N ⊞₂ X.ζ N' :=
  (X.witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_eq_of_disjoint_lem_4 h h' d).symm
private theorem matrix_linear_eq_lem_640 {a : ℕ} {v w : IsSubmoduleIffPred42 p m} (core_arithmetic_eq_lem_15176 : v a = 1) (hw : w a = 1) :
    (X.ζ (coreArithmeticDef_62 v)).schemes_curves_eq_lem_2 = (X.ζ (coreArithmeticDef_62 w)).schemes_curves_eq_lem_2 :=
  (X.matrix_linear_eq_lem_7534 (Submodule.fg_span_singleton v) (MatrixLinearNs2354.matrix_linear_eq_lem_1352 a)
    (MatrixLinearNs2354.submodule_eq_lem_44 core_arithmetic_eq_lem_15176)).symm.schemes_curves_eq_lem_2.trans
    (X.matrix_linear_eq_lem_7534 (Submodule.fg_span_singleton w) (MatrixLinearNs2354.matrix_linear_eq_lem_1352 a)
      (MatrixLinearNs2354.submodule_eq_lem_44 hw)).symm.schemes_curves_eq_lem_2.symm
theorem abs_eq_lem_1526 {a : ℕ} {v : IsSubmoduleIffPred42 p m} (h : v a = 1) : (X.ζ (coreArithmeticDef_62 v)).schemes_curves_eq_lem_2 = (X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))).schemes_curves_eq_lem_2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact X.matrix_linear_eq_lem_640 h (by simp)
  exact (X.matrix_linear_eq_lem_640 h (w := convexMeasureDef_40 0 + convexMeasureDef_40 a) (by simp [Finsupp.single_apply, ha])).trans
    (X.matrix_linear_eq_lem_640 (a := 0) (by simp [Finsupp.single_apply, ha, ha.symm]) (by simp))
theorem matrix_linear_eq_zero_lem_912 (c : ℝ) : (X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))).schemes_curves_eq_lem_2 {c} = 0 :=
  X.witt_subspace_eq_of_mvpoly_poly_lem_350.coreArithmeticDef_56 (.inl (Submodule.fg_span_singleton _)) (fun h0 => by
    have e := X.witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_eq_lem_11436 (N := coreArithmeticDef_62 (convexMeasureDef_40 0)) (Submodule.fg_span_singleton _)
    have l : logDef_34 (mvpolyPolyDef_42 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m) (m + 1)) ⊥ = _ := matrix_linear_eq_lem_8304 (zmod_iff_lem_54 1 0) le_rfl
    simp [mvpolyPolyDef_42] at l
    simp [h0, l] at e
    exact e.elim X.witt_subspace_eq_of_mvpoly_poly_lem_350.pos.ne' (by positivity)) c
theorem convex_measure_eq_lem_7418 : ∃ C : ConvexMeasureNs992 (ℕ → ℝ) (Ω.Sub Unit), ∀ l c,
    C.cell {x | c ≤ x l} = (X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 l))).step c ∧
      C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c := by
  obtain ⟨C, h, -⟩ := (X.witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_eq_lem_2234 1).convex_measure_eq_lem_7418
  exact ⟨C, h⟩
def C : ConvexMeasureNs992 (ℕ → ℝ) (Ω.Sub Unit) := X.convex_measure_eq_lem_7418.choose
def _root_.PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 (k : ℕ →₀ ℤ) (x : ℕ → ℝ) : ℝ := k.sum fun l c => c * x l
private theorem abs_le_lem_2162 (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ x l} = (X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 l))).step c :=
  (X.convex_measure_eq_lem_7418.choose_spec l c).1
private theorem abs_eq_zero_lem_400 (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.convex_measure_eq_lem_7418.choose_spec l c).2
private theorem matrix_linear_eq_zero_lem_1434 (a : ℕ) : ConvexMeasureCellNs2 X.C fun x => x a :=
  ⟨measurable_pi_apply a, ConvexMeasureNs2146.convex_measure_prop_of_measurable_abs_lem_2 _ (measurable_pi_apply a) (X.abs_le_lem_2162 a)⟩
private theorem schemes_curves_eq_zero_of_submodule_lem : matrix_linear_prop_of_mvpoly_poly_lem_16 0 = 0 := funext fun _ => Finsupp.sum_zero_index
private theorem matrix_linear_eq_lem_13622 (a : ℕ) : matrix_linear_prop_of_mvpoly_poly_lem_16 (Finsupp.single a 1) = fun x => x a :=
  funext fun x => by simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
private theorem polynomial_rings_eq_lem_3152 (k k' : ℕ →₀ ℤ) : matrix_linear_prop_of_mvpoly_poly_lem_16 (k + k') = matrix_linear_prop_of_mvpoly_poly_lem_16 k + matrix_linear_prop_of_mvpoly_poly_lem_16 k' :=
  funext fun _ => Finsupp.sum_add_index' (by simp) fun _ _ _ => by push_cast; ring
private theorem matrix_linear_eq_lem_4900 (c : ℤ) (k : ℕ →₀ ℤ) : matrix_linear_prop_of_mvpoly_poly_lem_16 (c • k) = fun x => c * matrix_linear_prop_of_mvpoly_poly_lem_16 k x :=
  funext fun x => by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Finsupp.sum_smul_index, Finsupp.mul_sum, mul_assoc]
private theorem matrix_linear_eq_lem_9500 (k : ℕ →₀ ℤ) : matrix_linear_prop_of_mvpoly_poly_lem_16 (-k) = -matrix_linear_prop_of_mvpoly_poly_lem_16 k :=
  funext fun x => by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Finsupp.sum_neg_index, Finsupp.sum]
theorem matrix_linear_eq_lem_7132 (k : ℕ →₀ ℤ) : ConvexMeasureCellNs2 X.C (matrix_linear_prop_of_mvpoly_poly_lem_16 k) := by
  induction k using Finsupp.induction_linear with
  | zero => rw [schemes_curves_eq_zero_of_submodule_lem]; exact ⟨measurable_zero, .zero⟩
  | add k k' h h' => rw [polynomial_rings_eq_lem_3152]; exact h.add h'
  | single a c =>
    rw [← Finsupp.smul_single_one, matrix_linear_eq_lem_4900]; exact (matrix_linear_eq_lem_13622 a ▸ X.matrix_linear_eq_zero_lem_1434 a).mul c
def core_arithmetic_le_lem_114 (k : ℕ →₀ ℤ) : ConvexMeasureCellNs8 Ω := IsAbsLePred24 (X.matrix_linear_eq_lem_7132 k)
def matrixLinearDef_216 (a : ℕ) : ConvexMeasureCellNs8 Ω := X.core_arithmetic_le_lem_114 (Finsupp.single a 1)
private theorem submodule_eq_lem_168 {k : ℕ →₀ ℤ} {f : (ℕ → ℝ) → ℝ} (e : matrix_linear_prop_of_mvpoly_poly_lem_16 k = f)
    (hf : ConvexMeasureCellNs2 X.C f) : X.core_arithmetic_le_lem_114 k = IsAbsLePred24 hf := by
  subst e; rfl
private theorem submodule_eq_lem_162 (a : ℕ) :
    X.matrixLinearDef_216 a = X.prod_mem_of_submodule_lem_12 (Submodule.fg_span_singleton (convexMeasureDef_40 a)) (MatrixLinearNs2354.matrix_linear_eq_lem_1352 a)
      (MatrixLinearNs2354.submodule_eq_lem_44 (by simp)) :=
  (X.submodule_eq_lem_168 (matrix_linear_eq_lem_13622 a) (X.matrix_linear_eq_zero_lem_1434 a)).trans (convex_measure_eq_of_abs_lem_16 _ (X.abs_le_lem_2162 a) (X.abs_eq_zero_lem_400 a))
private theorem matrix_linear_eq_lem_9518 (k k' : ℕ →₀ ℤ) :
    (X.core_arithmetic_le_lem_114 (k + k')).up = (X.core_arithmetic_le_lem_114 k).up ⊞₂ (X.core_arithmetic_le_lem_114 k').up ∧
      (X.core_arithmetic_le_lem_114 (k + k')).deriv_norm_integral_le_lem_2 = (X.core_arithmetic_le_lem_114 k).deriv_norm_integral_le_lem_2 ⊞₂ (X.core_arithmetic_le_lem_114 k').deriv_norm_integral_le_lem_2 := by
  have h : (X.matrix_linear_eq_lem_7132 (k + k')).mem.toLp _ =
      (X.matrix_linear_eq_lem_7132 k).mem.toLp _ + (X.matrix_linear_eq_lem_7132 k').mem.toLp _ := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff, polynomial_rings_eq_lem_3152]
  exact ⟨(congrArg X.C.core_arithmetic_eq_of_matrix_lem_476 h).trans (X.C.convex_measure_eq_lem_2026 _ _),
    (congrArg (X.C.core_arithmetic_eq_of_matrix_lem_476 <| - ·) h).trans ((congrArg X.C.core_arithmetic_eq_of_matrix_lem_476 (neg_add _ _)).trans (X.C.convex_measure_eq_lem_2026 _ _))⟩
private theorem matrix_linear_eq_zero_lem_16 : (X.core_arithmetic_le_lem_114 0).up = 0 ∧ (X.core_arithmetic_le_lem_114 0).deriv_norm_integral_le_lem_2 = 0 := by
  have h : (X.matrix_linear_eq_lem_7132 0).mem.toLp _ = 0 :=
    Lp.eq_zero_iff_ae_eq_zero.2 ((MemLp.coeFn_toLp _).trans (by rw [schemes_curves_eq_zero_of_submodule_lem]))
  exact ⟨(congrArg X.C.core_arithmetic_eq_of_matrix_lem_476 h).trans X.C.convex_measure_eq_zero_lem_44,
    (congrArg (X.C.core_arithmetic_eq_of_matrix_lem_476 <| - ·) h).trans ((congrArg X.C.core_arithmetic_eq_of_matrix_lem_476 neg_zero).trans X.C.convex_measure_eq_zero_lem_44)⟩
theorem matrix_linear_eq_lem_11110 (a : ℕ) : (X.matrixLinearDef_216 a).up = X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 a)) := congrArg ConvexMeasureCellNs8.up (X.submodule_eq_lem_162 a)
theorem matrix_linear_mem_lem_578 (a : ℕ) : (X.matrixLinearDef_216 a).deriv_norm_integral_le_lem_2 = X.ζ (hyp 1 a) := congrArg ConvexMeasureCellNs8.deriv_norm_integral_le_lem_2 (X.submodule_eq_lem_162 a)
private theorem matrix_linear_eq_lem_9590 (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.core_arithmetic_le_lem_114 k).up = X.ζ (MatrixLinearNs2354.co p m s) ∧
      (X.core_arithmetic_le_lem_114 k).deriv_norm_integral_le_lem_2 = X.ζ (MatrixLinearNs2354.co p m (s : Set ℕ)ᶜ) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl : k = 0 := Finsupp.ext fun l => by simp [hk]
    simp [X.matrix_linear_eq_zero_lem_16, X.witt_subspace_eq_of_mvpoly_poly_lem_350.bot, X.witt_subspace_eq_of_mvpoly_poly_lem_350.top]
  | insert a s ha ih =>
    obtain ⟨u, d⟩ := ih (k := k - Finsupp.single a 1) fun l => by
      simp [hk, Finsupp.single_apply]; split_ifs <;> simp_all
    have w := X.matrix_linear_eq_lem_9518 (k - Finsupp.single a 1) (Finsupp.single a 1)
    have cd :
        Codisjoint (MatrixLinearNs2354.co p m (s : Set ℕ)ᶜ) (MatrixLinearNs2354.co p m {a}ᶜ) := by
      rw [codisjoint_iff, ← Finsupp.supported_union, ← Set.compl_inter,
        Set.inter_singleton_eq_empty.2 ha, Set.compl_empty, Finsupp.supported_univ]
    rw [sub_add_cancel, u, d, show X.core_arithmetic_le_lem_114 (Finsupp.single a 1) = X.matrixLinearDef_216 a from rfl, matrix_linear_eq_lem_11110, matrix_linear_mem_lem_578, coreArithmeticDef_62,
      MatrixLinearNs2354.submodule_supp_iff_lem_2, MatrixLinearNs2354.submodule_supp_eq_lem_4,
      X.witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_eq_of_disjoint_lem_4 (.inl (MatrixLinearNs2354.submodule_supp_eq_lem s))
        (.inl (by simpa using MatrixLinearNs2354.submodule_supp_eq_lem {a}))
        (Finsupp.disjoint_supported_supported (Set.disjoint_singleton_right.2 ha)),
      X.witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_eq_lem_7054 (.inr (MatrixLinearNs2354.supp_zmod_eq_lem (by simp)))
        (.inr (MatrixLinearNs2354.supp_zmod_eq_lem (by simp))) cd,
      ← Finsupp.supported_union, ← Finsupp.supported_inter, ← Set.compl_union, Set.union_singleton,
      ← Finset.coe_insert] at w
    exact w
theorem matrix_linear_eq_lem_9328 (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.core_arithmetic_le_lem_114 k).up = X.ζ (suppAbsDef p m k 1) ∧ (X.core_arithmetic_le_lem_114 k).deriv_norm_integral_le_lem_2 = X.ζ (suppAbsDef p m k 0) := by
  have e1 : {l | k l = 1} = (s : Set ℕ) := by ext l; by_cases l ∈ s <;> simp [hk, *]
  have e0 : {l | k l = 0} = (s : Set ℕ)ᶜ := by ext l; by_cases l ∈ s <;> simp [hk, *]
  rw [suppAbsDef, suppAbsDef, e1, e0]
  exact X.matrix_linear_eq_lem_9590 s hk
theorem matrix_linear_eq_lem_8248 : X.convex_measure_le_lem_54 0 = X.matrixLinearDef_216 0 := by
  rw [submodule_eq_lem_162]; exact ConvexMeasureCellNs8.ext (by simp [MatrixLinearNs850.convex_measure_le_lem_54, MatrixLinearNs850.prod_mem_of_submodule_lem_12]) rfl
theorem matrix_linear_eq_lem_6400 (k : ℕ →₀ ℤ) : X.core_arithmetic_le_lem_114 (-k) = (X.core_arithmetic_le_lem_114 k).mvpoly_poly_eq_lem_14 := by
  have h : (X.matrix_linear_eq_lem_7132 (-k)).mem.toLp _ = -(X.matrix_linear_eq_lem_7132 k).mem.toLp _ := by
    rw [← MemLp.toLp_neg, MemLp.toLp_eq_toLp_iff, matrix_linear_eq_lem_9500]
  exact ConvexMeasureCellNs8.ext (congrArg X.C.core_arithmetic_eq_of_matrix_lem_476 h)
    ((congrArg (X.C.core_arithmetic_eq_of_matrix_lem_476 <| - ·) h).trans (congrArg X.C.core_arithmetic_eq_of_matrix_lem_476 (neg_neg _)))
theorem abs_ne_zero_lem_298 (k k' : ℕ →₀ ℤ) : (X.core_arithmetic_le_lem_114 k).WittSubspacePointsNs4 (X.core_arithmetic_le_lem_114 k').up ∧ (X.core_arithmetic_le_lem_114 k).WittSubspacePointsNs4 (X.core_arithmetic_le_lem_114 k').deriv_norm_integral_le_lem_2 :=
  ⟨X.C.convex_measure_eq_lem_966 _ _, X.C.convex_measure_eq_lem_966 _ _⟩
private theorem abs_eq_lem_1198 (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) :
    ((MatrixLinearNs2354.co p m {l | k l = c}).FG ∧ MatrixLinearNs1254 (MatrixLinearNs2354.co p m {l | k l = c}ᶜ)) ∧
    (X.core_arithmetic_le_lem_114 (MatrixLinearNs2354.propIndicator k c)).up = X.ζ (MatrixLinearNs2354.co p m {l | k l = c}) ∧
      (X.core_arithmetic_le_lem_114 (MatrixLinearNs2354.propIndicator k c)).deriv_norm_integral_le_lem_2 = X.ζ (MatrixLinearNs2354.co p m {l | k l = c}ᶜ) := by
  have fin : {l | k l = c}.Finite :=
    k.finite_support.subset fun l (h : k l = c) => Function.mem_support.2 (h ▸ hc)
  obtain ⟨u, d⟩ := X.matrix_linear_eq_lem_9590 fin.toFinset (k := MatrixLinearNs2354.propIndicator k c) fun l => by
    simp [MatrixLinearNs2354.sum_mem_lem_1978 k hc]
  rw [fin.coe_toFinset] at u d
  exact ⟨⟨fin.coe_toFinset ▸ MatrixLinearNs2354.submodule_supp_eq_lem _,
    MatrixLinearNs2354.supp_zmod_eq_lem (by simpa using fin)⟩, u, d⟩
private def matrixLinearDef_754 (z : Ω.F) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | (X.core_arithmetic_le_lem_114 k).WittSubspacePointsNs4 z}
  zero_mem' := by
    change FilteredRingGrading.WittSubspacePointsNs4 _ _ z
    rw [X.matrix_linear_eq_zero_lem_16.1, X.matrix_linear_eq_zero_lem_16.2]
    exact fun a => by simp [FilteredRingGrading.ConvexMeasureShiftNs2]
  add_mem' {k k'} h h' := by
    change FilteredRingGrading.WittSubspacePointsNs4 _ _ z
    rw [(X.matrix_linear_eq_lem_9518 k k').1, (X.matrix_linear_eq_lem_9518 k k').2]
    exact (X.core_arithmetic_le_lem_114 k').matrix_linear_eq_lem_3368.core_arithmetic_prop_lem_1120 (X.core_arithmetic_le_lem_114 k).matrix_linear_eq_lem_3368 (X.abs_ne_zero_lem_298 k' k).1 (X.abs_ne_zero_lem_298 k' k).2 h' h
  neg_mem' {k} h := by
    change (X.core_arithmetic_le_lem_114 (-k)).WittSubspacePointsNs4 z
    rw [matrix_linear_eq_lem_6400]
    exact FilteredRingGrading.WittSubspacePointsNs4.symm h
theorem sum_mem_lem_1840 {k : ℕ →₀ ℤ} {N : CoreArithmeticNs3798 p m} (h : MatrixLinearNs1468 N) (e : WittSubspaceNs908 k N) :
    (X.core_arithmetic_le_lem_114 k).WittSubspacePointsNs4 (X.ζ N) := by
  have mem : ∀ c, MatrixLinearNs2354.propIndicator k c ∈ X.matrixLinearDef_754 (X.ζ N) := fun c => by
    rcases eq_or_ne c 0 with rfl | hc
    · rw [MatrixLinearNs2354.matrix_linear_ne_zero_lem_410]; exact zero_mem _
    obtain ⟨⟨fg, cof⟩, u, d⟩ := X.abs_eq_lem_1198 k hc
    change FilteredRingGrading.WittSubspacePointsNs4 (X.core_arithmetic_le_lem_114 _).up (X.core_arithmetic_le_lem_114 _).deriv_norm_integral_le_lem_2 _
    rw [u, d]
    exact X.witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_prop_lem_2038 fg cof (MatrixLinearNs2354.submodule_supp_eq_lem_2 _) h
      (MatrixLinearNs2354.abs_eq_lem_1302 e c)
  rw [← MatrixLinearNs2354.sum_eq_lem_2570 k subset_rfl]
  show _ ∈ X.matrixLinearDef_754 (X.ζ N)
  exact sum_mem fun c _ => zsmul_mem (mem c) c
theorem matrix_linear_eq_lem_7750 (k k' : ℕ →₀ ℤ) (f : ℝ → AlgClosureLoc6 p) : (X.core_arithmetic_le_lem_114 k).ConvexMeasureCellNs6 ((X.core_arithmetic_le_lem_114 k').polynomial_rings_eq_lem_74 f) :=
  ConvexMeasureCellNs8.convex_measure_eq_lem_7444 (X.abs_ne_zero_lem_298 k k').1 (X.abs_ne_zero_lem_298 k k').2 f
private def matrixLinearDef_432 (g : MatrixLinearNs806 p m) : AddSubgroup ((ℕ →₀ ℤ) × (ℕ →₀ ℤ)) where
  carrier := {q | X.coreArithmeticDef_2050 g (X.core_arithmetic_le_lem_114 q.1) = X.core_arithmetic_le_lem_114 q.2}
  zero_mem' :=
    ConvexMeasureCellNs8.ext ((congrArg (X.act.convexMeasureDef_370 g) X.matrix_linear_eq_zero_lem_16.1).trans ((X.act.convex_measure_eq_zero_lem_500 g).trans X.matrix_linear_eq_zero_lem_16.1.symm))
    ((congrArg (X.act.convexMeasureDef_370 g) X.matrix_linear_eq_zero_lem_16.2).trans ((X.act.convex_measure_eq_zero_lem_500 g).trans X.matrix_linear_eq_zero_lem_16.2.symm))
  add_mem' {q q'} h h' := by
    have up : ∀ {N N'}, X.coreArithmeticDef_2050 g N = N' → X.act.convexMeasureDef_370 g N.up = N'.up := congrArg ConvexMeasureCellNs8.up
    have deriv_norm_integral_le_lem_2 : ∀ {N N'}, X.coreArithmeticDef_2050 g N = N' → X.act.convexMeasureDef_370 g N.deriv_norm_integral_le_lem_2 = N'.deriv_norm_integral_le_lem_2 := congrArg ConvexMeasureCellNs8.deriv_norm_integral_le_lem_2
    refine ConvexMeasureCellNs8.ext ?_ ?_
    · change X.act.convexMeasureDef_370 g (X.core_arithmetic_le_lem_114 (q.1 + q'.1)).up = (X.core_arithmetic_le_lem_114 (q.2 + q'.2)).up
      rw [(X.matrix_linear_eq_lem_9518 _ _).1, (X.matrix_linear_eq_lem_9518 _ _).1, X.act.core_arithmetic_eq_lem_24402, up h, up h']
    · change X.act.convexMeasureDef_370 g (X.core_arithmetic_le_lem_114 (q.1 + q'.1)).deriv_norm_integral_le_lem_2 = (X.core_arithmetic_le_lem_114 (q.2 + q'.2)).deriv_norm_integral_le_lem_2
      rw [(X.matrix_linear_eq_lem_9518 _ _).2, (X.matrix_linear_eq_lem_9518 _ _).2, X.act.core_arithmetic_eq_lem_24402, deriv_norm_integral_le_lem_2 h, deriv_norm_integral_le_lem_2 h']
  neg_mem' {q} h := by
    change X.coreArithmeticDef_2050 g (X.core_arithmetic_le_lem_114 (-q.1)) = X.core_arithmetic_le_lem_114 (-q.2)
    rw [matrix_linear_eq_lem_6400, matrix_linear_eq_lem_6400]
    exact congrArg ConvexMeasureCellNs8.mvpoly_poly_eq_lem_14 h
private theorem matrix_linear_mem_lem_1882 {g : MatrixLinearNs806 p m} {k k' : ℕ →₀ ℤ} (h : MatrixLinearNs614 g k k') (c : ℤ) :
    (MatrixLinearNs2354.propIndicator k c, MatrixLinearNs2354.propIndicator k' c) ∈ X.matrixLinearDef_432 g := by
  show X.coreArithmeticDef_2050 g _ = _
  rcases eq_or_ne c 0 with rfl | hc
  · rw [MatrixLinearNs2354.matrix_linear_ne_zero_lem_410, MatrixLinearNs2354.matrix_linear_ne_zero_lem_410]; exact (X.matrixLinearDef_432 g).zero_mem
  obtain ⟨⟨f, cf⟩, u, d⟩ := X.abs_eq_lem_1198 k hc
  obtain ⟨-, u', d'⟩ := X.abs_eq_lem_1198 k' hc
  refine ConvexMeasureCellNs8.ext ?_ ?_
  · change X.act.convexMeasureDef_370 g _ = _
    rw [u, u', X.zmod_eq_lem_226 g _ (.inl f)]
    exact congrArg X.ζ (h c)
  · change X.act.convexMeasureDef_370 g _ = _
    rw [d, d', X.zmod_eq_lem_226 g _ (.inr cf), MatrixLinearNs2354.supp_abs_ne_lem, MatrixLinearNs2354.supp_abs_ne_lem]
    simp only [matrix_linear_eq_lem_120, Submodule.map_iSup]
    exact congrArg X.ζ (iSup_congr fun c' => h c')
theorem sum_mem_lem_1464 {g : MatrixLinearNs806 p m} {k k' : ℕ →₀ ℤ} (h : MatrixLinearNs614 g k k') : X.coreArithmeticDef_2050 g (X.core_arithmetic_le_lem_114 k) = X.core_arithmetic_le_lem_114 k' := by
  have e : ((k, k') : _ × _) = ∑ c ∈ k.frange ∪ k'.frange,
      c • (MatrixLinearNs2354.propIndicator k c, MatrixLinearNs2354.propIndicator k' c) :=
    Prod.ext (by simp [Prod.fst_sum, MatrixLinearNs2354.sum_eq_lem_2570 k Finset.subset_union_left])
      (by simp [Prod.snd_sum, MatrixLinearNs2354.sum_eq_lem_2570 k' Finset.subset_union_right])
  have : (k, k') ∈ X.matrixLinearDef_432 g := by
    rw [e]; exact sum_mem fun c _ => zsmul_mem (X.matrix_linear_mem_lem_1882 h c) c
  exact this
theorem matrix_linear_eq_lem_6670 {g : MatrixLinearNs806 p m} (h : matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0) {u : IsSubmoduleIffPred42 p m}
    (hu : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 + u.erase 0) (v : IsSubmoduleIffPred42 p m) :
    X.coreArithmeticDef_2050 g (X.convex_measure_le_lem_54 v) = X.convex_measure_le_lem_54 (u + g.1 (v.erase 0)) := by
  have m0 : (g.1 (v.erase 0)) 0 = 0 :=
    zmod_iff_lem_72.1 (h ▸ (Submodule.mem_map_of_mem (zmod_iff_lem_72.2 (by simp)) :
      g.1 (v.erase 0) ∈ matrix_linear_eq_lem_120 g (hyp 1 0)))
  refine ConvexMeasureCellNs8.ext ?_ ((X.zmod_eq_lem_226 g _ (.inr (MatrixLinearNs2354.matrix_linear_eq_lem_1352 0))).trans (congrArg X.ζ h))
  show X.act.convexMeasureDef_370 g (X.ζ (.span _ {_})) = X.ζ (.span _ {_})
  rw [X.zmod_eq_lem_226 g _ (.inl (Submodule.fg_span_singleton _)), matrix_linear_eq_lem_120, Submodule.map_span,
    Set.image_singleton]
  congr 3
  rw [LinearEquiv.coe_toLinearMap, map_add, hu, Finsupp.erase_add, add_assoc]
  congr 2
  ext l
  rcases eq_or_ne l 0 with rfl | hl <;> simp [*]
theorem submodule_eq_lem_84 (v : IsSubmoduleIffPred42 p m) {N : CoreArithmeticNs3798 p m} (h : MatrixLinearNs1468 N) (hN : N ≤ hyp 1 0) :
    (X.convex_measure_le_lem_54 v).WittSubspacePointsNs4 (X.ζ N) :=
  X.witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_lem_2440 (Submodule.fg_span_singleton _) (MatrixLinearNs2354.matrix_linear_eq_lem_1352 0)
    (MatrixLinearNs2354.submodule_eq_lem_44 (by simp)) h (.inr hN)
variable {X} {k k' : ℕ →₀ ℤ} {y : ℕ → ι → Ω.F}
theorem matrix_linear_eq_lem_4122 (h : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p y) (h' : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k') p y) : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 (k + k')) p y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD i =>
    X.submodule_eq_lem_168 (polynomial_rings_eq_lem_3152 k k') ((X.matrix_linear_eq_lem_7132 k).add (X.matrix_linear_eq_lem_7132 k')) ▸ convex_measure_eq_lem_4314 _ _ (hD.1 i) (hD.2 i)⟩
theorem matrix_linear_eq_lem_7660 (h : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p y) : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 (-k)) p y := X.matrix_linear_eq_lem_6400 k ▸ h.mvpoly_poly_eq_lem_14
theorem matrix_linear_eq_lem_13180 (h : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p y) (h' : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k') p y) (t : ι → (AlgClosureLoc6 p)ˣ) :
    CoreArithmeticNs1194 p (fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (k + k')).tor p D (t i)) • y D i)
      fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 k).tor p D (t i) * (X.core_arithmetic_le_lem_114 k').tor p D (t i)) • y D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD i =>
    X.submodule_eq_lem_168 (polynomial_rings_eq_lem_3152 k k') ((X.matrix_linear_eq_lem_7132 k).add (X.matrix_linear_eq_lem_7132 k')) ▸
      convex_measure_prop_lem_1734 _ _ (Fact.out : p.Prime).ne_zero (hD.1 i) (hD.2 i) (t i)⟩
theorem matrix_linear_eq_lem_1492 {y : Ω.F} (e : ℕ)
    (h : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 ((p ^ e : ℤ) • k)) p fun _ (_ : Unit) => y) :
    ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p fun _ (_ : Unit) => y := by
  have he : matrix_linear_prop_of_mvpoly_poly_lem_16 ((p ^ e : ℤ) • k) = fun x => (p : ℝ) ^ e * matrix_linear_prop_of_mvpoly_poly_lem_16 k x := by
    rw [matrix_linear_eq_lem_4900]; push_cast; rfl
  obtain ⟨c, hc⟩ := h
  refine ⟨c * p ^ e, (((tendsto_sub_atTop_nat e).eventually hc).and (eventually_ge_atTop e)).mono
    fun D hD => ?_⟩
  rw [← Nat.sub_add_cancel hD.2]
  exact fun _ => convex_measure_prop_lem_968 _ (Fact.out : p.Prime).ne_zero e
    (X.submodule_eq_lem_168 he ((X.matrix_linear_eq_lem_7132 k).mul _) ▸ hD.1 ())
end MatrixLinearNs850

end PlacedTensorLiouville.MatrixLinearNs1650
