module

public import Proofs.WittSubspace.MatrixLinearNs1650WittSubspaceEq
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureNs2114
import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2354SubmoduleSuppEq
import Proofs.ConvexMeasure.ConvexMeasureNs2146ConvexMeasureMeasurable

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
theorem matrix_linear_eq_lem_6832 (a : ℕ) (u v : IsSubmoduleIffPred42 p m) : zmodDef_188 a (-u) (zmodDef_188 a u v) = v := by simp [matrix_linear_eq_lem_13614]
def convexMeasureDef_476 (a : ℕ) (u : IsSubmoduleIffPred42 p m) : MatrixLinearNs806 p m :=
  ⟨{ zmodDef_188 a u with
      invFun := zmodDef_188 a (-u), left_inv := matrix_linear_eq_lem_6832 a u, right_inv := fun v => by simpa using matrix_linear_eq_lem_6832 a (-u) v },
    (eventually_gt_atTop a).mono fun l hl => by
      change zmodDef_188 a u _ = _
      simp [matrix_linear_eq_lem_13614, Finsupp.single_eq_of_ne hl.ne]⟩
theorem matrix_linear_eq_lem_12624 (a : ℕ) (u v : IsSubmoduleIffPred42 p m) : (convexMeasureDef_476 a u).1 v = v + v a • u.erase a := rfl
theorem matrix_linear_eq_lem_618 (a : ℕ) (u u' : IsSubmoduleIffPred42 p m) : convexMeasureDef_476 a (u + u') = convexMeasureDef_476 a u * convexMeasureDef_476 a u' := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change _ = (convexMeasureDef_476 a u).1 ((convexMeasureDef_476 a u').1 v)
  simp only [matrix_linear_eq_lem_12624, Finsupp.erase_add, smul_add, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_same,
    _root_.smul_zero, add_zero]
  abel
theorem matrix_linear_eq_lem_3310 (a : ℕ) : convexMeasureDef_476 a (0 : IsSubmoduleIffPred42 p m) = 1 := Subtype.ext (LinearEquiv.ext fun v => by simp [matrix_linear_eq_lem_12624])
theorem zmod_iff_lem_72 {a : ℕ} {v : IsSubmoduleIffPred42 p m} : v ∈ hyp (1 : MatrixLinearNs806 p m) a ↔ v a = 0 := MatrixLinearNs2354.supp_iff_lem_42
def matrix_linear_iff_of_submodule_lem_24 (a : ℕ) : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m := LinearMap.id - (Finsupp.lsingle a).comp (Finsupp.lapply a)
def absDef_232 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : CoreArithmeticNs3798 p m := coreArithmeticDef_62 (p ^ i • (convexMeasureDef_40 a + s • convexMeasureDef_40 b)) ⊔ coreArithmeticDef_62 (p ^ (i + 1) • convexMeasureDef_40 b)
end Modules

variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}

namespace MatrixLinearNs850
def a : MatrixLinearNs806 p m →* ConvexMeasureLatticeNs (Ω.Sub Unit) := convexMeasureDef_806 X.act
theorem matrix_linear_eq_lem_3236 (g : MatrixLinearNs806 p m) {N : CoreArithmeticNs3798 p m} (h : MatrixLinearNs1468 N) : X.a g • X.ζ N = X.ζ (matrix_linear_eq_lem_120 g N) := X.zmod_eq_lem_226 g N h
def coreArithmeticDef_2050 (g : MatrixLinearNs806 p m) (N : ConvexMeasureCellNs8 Ω) : ConvexMeasureCellNs8 Ω := N.map (X.act.convex_measure_eq_lem_6806 g)
theorem matrix_linear_eq_lem_6324 (g : MatrixLinearNs806 p m) (N : ConvexMeasureCellNs8 Ω) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) :
    X.a g * convexMeasureDef_274 (N.tor p D t) = convexMeasureDef_274 ((X.coreArithmeticDef_2050 g N).tor p D t) * X.a g := by
  rw [a, convex_measure_eq_lem_4934, N.convex_measure_eq_lem_3018 (X.act.convex_measure_eq_lem_6806 g)]; rfl
theorem matrix_linear_eq_lem_860 {g : MatrixLinearNs806 p m} {N : ConvexMeasureCellNs8 Ω} {y : ℕ → ι → Ω.F} (h : ConvexMeasureCellNs4 N p y) :
    ConvexMeasureCellNs4 (X.coreArithmeticDef_2050 g N) p fun D i => X.a g • y D i :=
  h.imp fun _ hc => hc.mono fun _ hD i => (ConvexMeasureCellNs8.WittSubspaceNs26.convex_measure_iff_lem_4 (X.act.convex_measure_eq_lem_6806 g)).2 (hD i)

theorem matrix_linear_eq_lem_7534 {A A' : CoreArithmeticNs3798 p m} (hA : A.FG) (hA' : MatrixLinearNs1254 A') (h : IsCompl A A') : FilteredRingGrading.ConvexMeasureShiftNs (X.ζ A) (X.ζ A') :=
  X.witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_eq_lem_3368 (.inl hA) (.inr hA') h
def prod_mem_of_submodule_lem_12 {A A' : CoreArithmeticNs3798 p m} (hA : A.FG) (hA' : MatrixLinearNs1254 A') (h : IsCompl A A') : ConvexMeasureCellNs8 Ω := ⟨_, _, X.matrix_linear_eq_lem_7534 hA hA' h⟩
theorem matrix_linear_prop_lem_1602 {A A' N : CoreArithmeticNs3798 p m} (hA : A.FG) (hA' : MatrixLinearNs1254 A') (h : IsCompl A A') (hN : MatrixLinearNs1468 N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : (X.prod_mem_of_submodule_lem_12 hA hA' h).WittSubspacePointsNs4 (X.ζ N) := X.witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.polynomial_rings_prop_lem_2038 hA hA' h hN e
theorem witt_subspace_eq_lem_1744 {N N' : CoreArithmeticNs3798 p m} (h : MatrixLinearNs1468 N) (h' : MatrixLinearNs1468 N') (d : Disjoint N N') :
    X.ζ (N ⊔ N') = X.ζ N ⊞₂ X.ζ N' := (X.witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_eq_of_disjoint_lem_4 h h' d).symm
private theorem matrix_linear_eq_lem_640 {a : ℕ} {v w : IsSubmoduleIffPred42 p m} (core_arithmetic_eq_lem_15176 : v a = 1) (hw : w a = 1) :
    (X.ζ (coreArithmeticDef_62 v)).schemes_curves_eq_lem_2 = (X.ζ (coreArithmeticDef_62 w)).schemes_curves_eq_lem_2 := by
  have matrix_linear_eq_lem_3368 := fun {v : IsSubmoduleIffPred42 p m} (h : v a = 1) =>
    X.matrix_linear_eq_lem_7534 (Submodule.fg_span_singleton v) (MatrixLinearNs2354.matrix_linear_eq_lem_1352 a) (MatrixLinearNs2354.submodule_eq_lem_44 h)
  rw [(matrix_linear_eq_lem_3368 core_arithmetic_eq_lem_15176).symm.schemes_curves_eq_lem_2, (matrix_linear_eq_lem_3368 hw).symm.schemes_curves_eq_lem_2]
theorem abs_eq_lem_1526 {a : ℕ} {v : IsSubmoduleIffPred42 p m} (h : v a = 1) : (X.ζ (coreArithmeticDef_62 v)).schemes_curves_eq_lem_2 = (X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))).schemes_curves_eq_lem_2 := by
  rcases eq_or_ne a 0 with rfl | ne
  · exact X.matrix_linear_eq_lem_640 h (by simp)
  · exact (X.matrix_linear_eq_lem_640 (w := convexMeasureDef_40 0 + convexMeasureDef_40 a) h (by simp [ne])).trans (X.matrix_linear_eq_lem_640 (a := 0) (by simp [ne]) (by simp))
theorem matrix_linear_eq_zero_lem_912 (c : ℝ) : (X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))).schemes_curves_eq_lem_2 {c} = 0 := by
  have fg : (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)).FG := Submodule.fg_span_singleton _
  refine X.witt_subspace_eq_of_mvpoly_poly_lem_350.coreArithmeticDef_56 (.inl fg) (fun h0 => ?_) c
  have len : logDef_34 (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)) ⊥ = (m + 1 : ℕ) := by
    rw [coreArithmeticDef_62, ← matrix_linear_eq_lem_1652]
    exact matrix_linear_eq_lem_8304 (zmod_iff_lem_54 1 0) le_rfl
  have sq := X.witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_eq_lem_11436 fg
  rw [h0, len, convex_measure_iff_lem_362, zero_pow two_ne_zero] at sq
  exact (mul_pos X.witt_subspace_eq_of_mvpoly_poly_lem_350.pos (by positivity)).ne sq

theorem convex_measure_eq_lem_7418 : ∃ C : ConvexMeasureNs992 (ℕ → ℝ) (Ω.Sub Unit), ∀ l c,
    C.cell {x | c ≤ x l} = (X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 l))).step c ∧ C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_eq_lem_2234 1).convex_measure_eq_lem_7418.imp fun _ h => h.1
def C : ConvexMeasureNs992 (ℕ → ℝ) (Ω.Sub Unit) := X.convex_measure_eq_lem_7418.choose
def _root_.PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 (k : ℕ →₀ ℤ) (x : ℕ → ℝ) : ℝ := k.sum fun l c => c * x l
private theorem abs_le_lem_2162 (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ x l} = (X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 l))).step c :=
  (X.convex_measure_eq_lem_7418.choose_spec l c).1
private theorem abs_eq_zero_lem_400 (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.convex_measure_eq_lem_7418.choose_spec l c).2
private theorem schemes_curves_eq_zero_of_submodule_lem : matrix_linear_prop_of_mvpoly_poly_lem_16 0 = 0 := funext fun _ => Finsupp.sum_zero_index
private theorem matrix_linear_eq_lem_13622 (a : ℕ) : matrix_linear_prop_of_mvpoly_poly_lem_16 (Finsupp.single a 1) = fun x => x a := by
  funext x
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
private theorem polynomial_rings_eq_lem_3152 (k k' : ℕ →₀ ℤ) : matrix_linear_prop_of_mvpoly_poly_lem_16 (k + k') = matrix_linear_prop_of_mvpoly_poly_lem_16 k + matrix_linear_prop_of_mvpoly_poly_lem_16 k' :=
  funext fun _ => Finsupp.sum_add_index' (by simp) (by simp [add_mul])
private theorem matrix_linear_eq_lem_4900 (c : ℤ) (k : ℕ →₀ ℤ) : matrix_linear_prop_of_mvpoly_poly_lem_16 (c • k) = fun x => c * matrix_linear_prop_of_mvpoly_poly_lem_16 k x := by
  funext x
  rw [matrix_linear_prop_of_mvpoly_poly_lem_16, Finsupp.sum_smul_index' (by simp), matrix_linear_prop_of_mvpoly_poly_lem_16, Finsupp.mul_sum]
  simp [mul_assoc]
private theorem matrix_linear_eq_lem_9500 (k : ℕ →₀ ℤ) : matrix_linear_prop_of_mvpoly_poly_lem_16 (-k) = -matrix_linear_prop_of_mvpoly_poly_lem_16 k := by
  funext x
  simpa using congrFun (matrix_linear_eq_lem_4900 (-1) k) x
theorem matrix_linear_eq_lem_7132 (k : ℕ →₀ ℤ) : ConvexMeasureCellNs2 X.C (matrix_linear_prop_of_mvpoly_poly_lem_16 k) :=
  ⟨Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).const_mul _, memLp_finsetSum _ fun l _ =>
    (ConvexMeasureNs2146.convex_measure_prop_of_measurable_abs_lem_2 X.C (measurable_pi_apply l) (X.abs_le_lem_2162 l)).const_mul _⟩
def core_arithmetic_le_lem_114 (k : ℕ →₀ ℤ) : ConvexMeasureCellNs8 Ω := IsAbsLePred24 (X.matrix_linear_eq_lem_7132 k)
def matrixLinearDef_216 (a : ℕ) : ConvexMeasureCellNs8 Ω := X.core_arithmetic_le_lem_114 (Finsupp.single a 1)
private theorem submodule_eq_lem_168 {k : ℕ →₀ ℤ} {f : (ℕ → ℝ) → ℝ} (e : matrix_linear_prop_of_mvpoly_poly_lem_16 k = f) (hf : ConvexMeasureCellNs2 X.C f) : X.core_arithmetic_le_lem_114 k = IsAbsLePred24 hf := by
  subst e
  rfl
private theorem submodule_eq_lem_162 (a : ℕ) :
    X.matrixLinearDef_216 a = X.prod_mem_of_submodule_lem_12 (Submodule.fg_span_singleton (convexMeasureDef_40 a)) (MatrixLinearNs2354.matrix_linear_eq_lem_1352 a) (MatrixLinearNs2354.submodule_eq_lem_44 (by simp)) :=
  (X.submodule_eq_lem_168 (matrix_linear_eq_lem_13622 a) (matrix_linear_eq_lem_13622 a ▸ X.matrix_linear_eq_lem_7132 _)).trans (convex_measure_eq_of_abs_lem_16 _ (X.abs_le_lem_2162 a) (X.abs_eq_zero_lem_400 a))
private theorem matrix_linear_eq_lem_9518 (k k' : ℕ →₀ ℤ) :
    (X.core_arithmetic_le_lem_114 (k + k')).up = (X.core_arithmetic_le_lem_114 k).up ⊞₂ (X.core_arithmetic_le_lem_114 k').up ∧ (X.core_arithmetic_le_lem_114 (k + k')).deriv_norm_integral_le_lem_2 = (X.core_arithmetic_le_lem_114 k).deriv_norm_integral_le_lem_2 ⊞₂ (X.core_arithmetic_le_lem_114 k').deriv_norm_integral_le_lem_2 := by
  rw [X.submodule_eq_lem_168 (polynomial_rings_eq_lem_3152 k k') ((X.matrix_linear_eq_lem_7132 k).add (X.matrix_linear_eq_lem_7132 k'))]
  have e := (X.matrix_linear_eq_lem_7132 k).mem.toLp_add (X.matrix_linear_eq_lem_7132 k').mem
  exact ⟨(congrArg X.C.core_arithmetic_eq_of_matrix_lem_476 e).trans (X.C.convex_measure_eq_lem_2026 _ _),
    (congrArg (fun f => X.C.core_arithmetic_eq_of_matrix_lem_476 (-f)) e).trans ((congrArg X.C.core_arithmetic_eq_of_matrix_lem_476 (neg_add _ _)).trans (X.C.convex_measure_eq_lem_2026 _ _))⟩
private theorem matrix_linear_eq_zero_lem_16 : (X.core_arithmetic_le_lem_114 0).up = 0 ∧ (X.core_arithmetic_le_lem_114 0).deriv_norm_integral_le_lem_2 = 0 := by
  rw [X.submodule_eq_lem_168 schemes_curves_eq_zero_of_submodule_lem ⟨measurable_zero, .zero⟩]
  exact ⟨X.C.convex_measure_eq_zero_lem_44, (congrArg X.C.core_arithmetic_eq_of_matrix_lem_476 neg_zero).trans X.C.convex_measure_eq_zero_lem_44⟩
theorem matrix_linear_eq_lem_11110 (a : ℕ) : (X.matrixLinearDef_216 a).up = X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 a)) := congrArg ConvexMeasureCellNs8.up (X.submodule_eq_lem_162 a)
theorem matrix_linear_mem_lem_578 (a : ℕ) : (X.matrixLinearDef_216 a).deriv_norm_integral_le_lem_2 = X.ζ (hyp 1 a) := congrArg ConvexMeasureCellNs8.deriv_norm_integral_le_lem_2 (X.submodule_eq_lem_162 a)
private theorem matrix_linear_eq_lem_9590 (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.core_arithmetic_le_lem_114 k).up = X.ζ (MatrixLinearNs2354.co p m s) ∧ (X.core_arithmetic_le_lem_114 k).deriv_norm_integral_le_lem_2 = X.ζ (MatrixLinearNs2354.co p m (s : Set ℕ)ᶜ) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl : k = 0 := Finsupp.ext (by simpa using hk)
    simpa [MatrixLinearNs2354.co, X.witt_subspace_eq_of_mvpoly_poly_lem_350.bot, X.witt_subspace_eq_of_mvpoly_poly_lem_350.top] using X.matrix_linear_eq_zero_lem_16
  | insert a s ha ih =>
    have split : k = Finsupp.single a 1 + k.erase a := by
      rw [← show k a = 1 by simp [hk], Finsupp.single_add_erase]
    obtain ⟨up, deriv_norm_integral_le_lem_2⟩ := ih (k := k.erase a) fun l => by
      rcases eq_or_ne l a with rfl | ne
      · simp [ha]
      · simp [hk, ne]
    have sub : ({a} : Set ℕ) ⊆ (s : Set ℕ)ᶜ := by simpa using ha
    rw [split, (X.matrix_linear_eq_lem_9518 _ _).1, (X.matrix_linear_eq_lem_9518 _ _).2, up, deriv_norm_integral_le_lem_2, ← matrixLinearDef_216, matrix_linear_eq_lem_11110, matrix_linear_mem_lem_578, coreArithmeticDef_62, MatrixLinearNs2354.submodule_supp_iff_lem_2, MatrixLinearNs2354.submodule_supp_eq_lem_4,
      Finset.coe_insert, Set.insert_eq, Set.compl_union]
    constructor
    · rw [MatrixLinearNs2354.co, MatrixLinearNs2354.co, MatrixLinearNs2354.co, Finsupp.supported_union]
      exact X.witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_eq_of_disjoint_lem_4 (.inl (by simpa using MatrixLinearNs2354.submodule_supp_eq_lem {a})) (.inl (MatrixLinearNs2354.submodule_supp_eq_lem s))
        (Finsupp.disjoint_supported_supported (Set.subset_compl_iff_disjoint_right.1 sub))
    · rw [MatrixLinearNs2354.co, MatrixLinearNs2354.co, MatrixLinearNs2354.co, Finsupp.supported_inter]
      exact X.witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_eq_lem_7054 (.inr (MatrixLinearNs2354.supp_zmod_eq_lem (by simp))) (.inr (MatrixLinearNs2354.supp_zmod_eq_lem (by simp)))
        ((MatrixLinearNs2354.submodule_supp_eq_lem_2 {a}).symm.codisjoint.mono_right (Finsupp.supported_mono sub))
theorem matrix_linear_eq_lem_9328 (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.core_arithmetic_le_lem_114 k).up = X.ζ (suppAbsDef p m k 1) ∧ (X.core_arithmetic_le_lem_114 k).deriv_norm_integral_le_lem_2 = X.ζ (suppAbsDef p m k 0) := by
  have one : {l | k l = 1} = (s : Set ℕ) := by
    ext l
    simp [hk]
  have zero : {l | k l = 0} = (s : Set ℕ)ᶜ := by
    ext l
    simp [hk]
  rw [suppAbsDef, suppAbsDef, one, zero]
  exact X.matrix_linear_eq_lem_9590 s hk
theorem matrix_linear_eq_lem_8248 : X.convex_measure_le_lem_54 0 = X.matrixLinearDef_216 0 := ConvexMeasureCellNs8.ext (by simp [matrix_linear_eq_lem_11110, convex_measure_le_lem_54]) (X.matrix_linear_mem_lem_578 0).symm
theorem matrix_linear_eq_lem_6400 (k : ℕ →₀ ℤ) : X.core_arithmetic_le_lem_114 (-k) = (X.core_arithmetic_le_lem_114 k).mvpoly_poly_eq_lem_14 := by
  rw [X.submodule_eq_lem_168 (matrix_linear_eq_lem_9500 k) ⟨(X.matrix_linear_eq_lem_7132 k).measurable_exp_eq_of_cont_lem_2.neg, (X.matrix_linear_eq_lem_7132 k).mem.neg⟩]
  have e := (X.matrix_linear_eq_lem_7132 k).mem.toLp_neg
  exact ConvexMeasureCellNs8.ext (congrArg X.C.core_arithmetic_eq_of_matrix_lem_476 e) ((congrArg (fun f => X.C.core_arithmetic_eq_of_matrix_lem_476 (-f)) e).trans (congrArg X.C.core_arithmetic_eq_of_matrix_lem_476 (neg_neg _)))
theorem abs_ne_zero_lem_298 (k k' : ℕ →₀ ℤ) : (X.core_arithmetic_le_lem_114 k).WittSubspacePointsNs4 (X.core_arithmetic_le_lem_114 k').up ∧ (X.core_arithmetic_le_lem_114 k).WittSubspacePointsNs4 (X.core_arithmetic_le_lem_114 k').deriv_norm_integral_le_lem_2 :=
  ⟨X.C.convex_measure_eq_lem_966 _ _, X.C.convex_measure_eq_lem_966 _ _⟩
private theorem abs_eq_lem_1198 (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) :
    ((MatrixLinearNs2354.co p m {l | k l = c}).FG ∧ MatrixLinearNs1254 (MatrixLinearNs2354.co p m {l | k l = c}ᶜ)) ∧
    (X.core_arithmetic_le_lem_114 (MatrixLinearNs2354.propIndicator k c)).up = X.ζ (MatrixLinearNs2354.co p m {l | k l = c}) ∧
      (X.core_arithmetic_le_lem_114 (MatrixLinearNs2354.propIndicator k c)).deriv_norm_integral_le_lem_2 = X.ζ (MatrixLinearNs2354.co p m {l | k l = c}ᶜ) := by
  have e : {l | k l = c} = (k.support.filter (k · = c) : Set ℕ) := by
    ext l
    simpa using fun h => h ▸ hc
  have mem : ∀ l, l ∈ k.support.filter (k · = c) ↔ k l = c := fun l => (Set.ext_iff.1 e l).symm
  rw [e]
  exact ⟨⟨MatrixLinearNs2354.submodule_supp_eq_lem _, MatrixLinearNs2354.supp_zmod_eq_lem (by rw [compl_compl]; exact Finset.finite_toSet _)⟩,
    X.matrix_linear_eq_lem_9590 _ fun l => by simp only [MatrixLinearNs2354.sum_mem_lem_1978 k hc, mem]⟩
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
theorem sum_mem_lem_1840 {k : ℕ →₀ ℤ} {N : CoreArithmeticNs3798 p m} (h : MatrixLinearNs1468 N) (e : WittSubspaceNs908 k N) : (X.core_arithmetic_le_lem_114 k).WittSubspacePointsNs4 (X.ζ N) := by
  have mem : ∑ c ∈ k.frange, c • MatrixLinearNs2354.propIndicator k c ∈ X.matrixLinearDef_754 (X.ζ N) := sum_mem fun c hc => zsmul_mem (by
    obtain ⟨⟨fg, cof⟩, up, deriv_norm_integral_le_lem_2⟩ := X.abs_eq_lem_1198 k (Finsupp.mem_frange.1 hc).1
    change FilteredRingGrading.WittSubspacePointsNs4 _ _ _
    rw [up, deriv_norm_integral_le_lem_2]
    exact X.matrix_linear_prop_lem_1602 fg cof (MatrixLinearNs2354.submodule_supp_eq_lem_2 _) h (MatrixLinearNs2354.abs_eq_lem_1302 e c)) c
  rwa [MatrixLinearNs2354.sum_eq_lem_2570 k subset_rfl] at mem
theorem matrix_linear_eq_lem_7750 (k k' : ℕ →₀ ℤ) (f : ℝ → AlgClosureLoc6 p) : (X.core_arithmetic_le_lem_114 k).ConvexMeasureCellNs6 ((X.core_arithmetic_le_lem_114 k').polynomial_rings_eq_lem_74 f) :=
  ConvexMeasureCellNs8.convex_measure_eq_lem_7444 (X.abs_ne_zero_lem_298 k k').1 (X.abs_ne_zero_lem_298 k k').2 f
private def matrixLinearDef_432 (g : MatrixLinearNs806 p m) : AddSubgroup ((ℕ →₀ ℤ) × (ℕ →₀ ℤ)) where
  carrier := {q | X.coreArithmeticDef_2050 g (X.core_arithmetic_le_lem_114 q.1) = X.core_arithmetic_le_lem_114 q.2}
  zero_mem' := ConvexMeasureCellNs8.ext ((congrArg (X.act.convexMeasureDef_370 g) X.matrix_linear_eq_zero_lem_16.1).trans ((X.act.convex_measure_eq_zero_lem_500 g).trans X.matrix_linear_eq_zero_lem_16.1.symm))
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
  rcases eq_or_ne c 0 with rfl | hc
  · rw [MatrixLinearNs2354.matrix_linear_ne_zero_lem_410, MatrixLinearNs2354.matrix_linear_ne_zero_lem_410]
    exact zero_mem _
  obtain ⟨⟨fg, cof⟩, up, deriv_norm_integral_le_lem_2⟩ := X.abs_eq_lem_1198 k hc
  obtain ⟨-, up', h_le_hyp_9062⟩ := X.abs_eq_lem_1198 k' hc
  have off : matrix_linear_eq_lem_120 g (MatrixLinearNs2354.co p m {l | k l = c}ᶜ) = MatrixLinearNs2354.co p m {l | k' l = c}ᶜ := by
    rw [MatrixLinearNs2354.supp_abs_ne_lem, MatrixLinearNs2354.supp_abs_ne_lem, matrix_linear_eq_lem_120, Submodule.map_iSup]
    exact iSup_congr fun c' => h c'
  refine ConvexMeasureCellNs8.ext ?_ ?_
  · change X.act.convexMeasureDef_370 g (X.core_arithmetic_le_lem_114 (MatrixLinearNs2354.propIndicator k c)).up = (X.core_arithmetic_le_lem_114 (MatrixLinearNs2354.propIndicator k' c)).up
    rw [up, up', X.zmod_eq_lem_226 g _ (.inl fg)]
    exact congrArg X.ζ (h c)
  · change X.act.convexMeasureDef_370 g (X.core_arithmetic_le_lem_114 (MatrixLinearNs2354.propIndicator k c)).deriv_norm_integral_le_lem_2 = (X.core_arithmetic_le_lem_114 (MatrixLinearNs2354.propIndicator k' c)).deriv_norm_integral_le_lem_2
    rw [deriv_norm_integral_le_lem_2, h_le_hyp_9062, X.zmod_eq_lem_226 g _ (.inr cof), off]
theorem sum_mem_lem_1464 {g : MatrixLinearNs806 p m} {k k' : ℕ →₀ ℤ} (h : MatrixLinearNs614 g k k') : X.coreArithmeticDef_2050 g (X.core_arithmetic_le_lem_114 k) = X.core_arithmetic_le_lem_114 k' := by
  have mem : ∑ c ∈ k.frange ∪ k'.frange, c • (MatrixLinearNs2354.propIndicator k c, MatrixLinearNs2354.propIndicator k' c) ∈ X.matrixLinearDef_432 g :=
    sum_mem fun c _ => zsmul_mem (X.matrix_linear_mem_lem_1882 h c) c
  have e : ∑ c ∈ k.frange ∪ k'.frange, c • (MatrixLinearNs2354.propIndicator k c, MatrixLinearNs2354.propIndicator k' c) = (k, k') :=
    Prod.ext (Prod.fst_sum.trans (MatrixLinearNs2354.sum_eq_lem_2570 k Finset.subset_union_left))
      (Prod.snd_sum.trans (MatrixLinearNs2354.sum_eq_lem_2570 k' Finset.subset_union_right))
  rwa [e] at mem
theorem matrix_linear_eq_lem_6670 {g : MatrixLinearNs806 p m} (h : matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0) {u : IsSubmoduleIffPred42 p m} (hu : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 + u.erase 0)
    (v : IsSubmoduleIffPred42 p m) : X.coreArithmeticDef_2050 g (X.convex_measure_le_lem_54 v) = X.convex_measure_le_lem_54 (u + g.1 (v.erase 0)) := by
  have off : g.1 (v.erase 0) 0 = 0 :=
    zmod_iff_lem_72.1 (h.le (Submodule.mem_map_of_mem (zmod_iff_lem_72.2 Finsupp.erase_same)))
  have e : g.1 (convexMeasureDef_40 0 + v.erase 0) = convexMeasureDef_40 0 + (u + g.1 (v.erase 0)).erase 0 := by
    rw [map_add, hu, Finsupp.erase_add, Finsupp.erase_of_notMem_support (f := g.1 _) (by simpa using off), add_assoc]
  refine ConvexMeasureCellNs8.ext ?_ ?_
  · refine (X.zmod_eq_lem_226 g _ (.inl (Submodule.fg_span_singleton _))).trans (congrArg X.ζ ?_)
    rw [matrix_linear_eq_lem_120, Submodule.map_span, Set.image_singleton]
    exact congrArg coreArithmeticDef_62 e
  · exact (X.zmod_eq_lem_226 g _ (.inr (MatrixLinearNs2354.matrix_linear_eq_lem_1352 0))).trans (congrArg X.ζ h)
theorem submodule_eq_lem_84 (v : IsSubmoduleIffPred42 p m) {N : CoreArithmeticNs3798 p m} (h : MatrixLinearNs1468 N) (hN : N ≤ hyp 1 0) : (X.convex_measure_le_lem_54 v).WittSubspacePointsNs4 (X.ζ N) :=
  X.witt_subspace_eq_of_mvpoly_poly_lem_350.toMatrixLinearNs722.matrix_linear_prop_lem_2440 (Submodule.fg_span_singleton _) (MatrixLinearNs2354.matrix_linear_eq_lem_1352 0) (MatrixLinearNs2354.submodule_eq_lem_44 (by simp)) h (.inr hN)

variable {X} {k k' : ℕ →₀ ℤ} {y : ℕ → ι → Ω.F}
theorem matrix_linear_eq_lem_4122 (h : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p y) (h' : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k') p y) : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 (k + k')) p y := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.submodule_eq_lem_168 (polynomial_rings_eq_lem_3152 k k') ((X.matrix_linear_eq_lem_7132 k).add (X.matrix_linear_eq_lem_7132 k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i => convex_measure_eq_lem_4314 _ _ (hD.1 i) (hD.2 i)⟩
theorem matrix_linear_eq_lem_7660 (h : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p y) : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 (-k)) p y := X.matrix_linear_eq_lem_6400 k ▸ h.mvpoly_poly_eq_lem_14
theorem matrix_linear_eq_lem_13180 (h : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p y) (h' : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k') p y) (t : ι → (AlgClosureLoc6 p)ˣ) :
    CoreArithmeticNs1194 p (fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (k + k')).tor p D (t i)) • y D i)
      fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 k).tor p D (t i) * (X.core_arithmetic_le_lem_114 k').tor p D (t i)) • y D i := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.submodule_eq_lem_168 (polynomial_rings_eq_lem_3152 k k') ((X.matrix_linear_eq_lem_7132 k).add (X.matrix_linear_eq_lem_7132 k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i =>
    convex_measure_prop_lem_1734 _ _ (Fact.out : p.Prime).ne_zero (hD.1 i) (hD.2 i) (t i)⟩
theorem matrix_linear_eq_lem_1492 {y : Ω.F} (e : ℕ) (h : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 ((p ^ e : ℤ) • k)) p fun _ (_ : Unit) => y) :
    ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p fun _ (_ : Unit) => y := by
  have card_norm_abs_eq_zero_lem : matrix_linear_prop_of_mvpoly_poly_lem_16 ((p ^ e : ℤ) • k) = fun x => (p : ℝ) ^ e * matrix_linear_prop_of_mvpoly_poly_lem_16 k x := by
    rw [matrix_linear_eq_lem_4900]
    norm_cast
  rw [X.submodule_eq_lem_168 card_norm_abs_eq_zero_lem ((X.matrix_linear_eq_lem_7132 k).mul _)] at h
  obtain ⟨c, h⟩ := h
  obtain ⟨D₀, h⟩ := eventually_atTop.1 h
  refine ⟨c * (p : ℝ) ^ e, (eventually_ge_atTop (D₀ + e)).mono fun D hD i => ?_⟩
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hD)
  exact convex_measure_prop_lem_968 _ (Fact.out : p.Prime).ne_zero e (h D (le_of_add_le_add_right hD) i)
end MatrixLinearNs850

end PlacedTensorLiouville.MatrixLinearNs1650
