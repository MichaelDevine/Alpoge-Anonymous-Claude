module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
import Proofs.CoreArithmetic.CoreArithmeticNs926InjSurjStruct
import Proofs.MatrixLinear.PlacedTensorLiouvilleSubmoduleIff28
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearSystemNs4
open ConvexMeasureNs826 CoreArithmeticNs170

variable {R : Type} [CommRing R]

section System
variable {M : CoreArithmeticNs170.{0} R} {κ : Type} [Fintype κ] {A B : M.Sub κ}

theorem matrix_linear_iff_of_matrix_lem_44 (t : Matrix κ κ M.matrixLinearDef_1282) (B : M.Sub κ) : ∃ X : M.Sub ((Unit ⊕ Unit) × κ), ∀ x,
    x ∈ X.1 ↔ (fun k => x (.inr (), k)) - matrixSumMatrixDef_36 t (fun k => x (.inl (), k)) ∈ B.1 := by
  classical
  refine ⟨(B.matrixDef_742 (Matrix.fromCols (-t) 1)).tensorLiouvilleDef_10
    (IsCoreArithmeticExistsPred526 R (Sum.elim (fun k => (.inl (), k)) fun k => (.inr (), k))), fun x => Sub.matrix_linear_iff_lem_450.trans ?_⟩
  refine iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [matrix_sum_iff_lem_4, Fintype.sum_sum_type, Matrix.one_apply, apply_ite, ite_apply, sub_eq_neg_add]

theorem submodule_eq_of_matrix_lem_2 (hBA : B ≤ A) (t : Matrix κ κ M.matrixLinearDef_1282) (hA : A.matrixMatrixDef_174 t ≤ A) (hB : B.matrixMatrixDef_174 t ≤ B) :
    ∃ g : (CoreArithmeticNs170.cont_measurable_norm_eq_lem A B hBA).matrixLinearDef_1282, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨matrixSumMatrixDef_36 t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  let g : Module.End R (CoreArithmeticNs170.cont_measurable_norm_eq_lem A B hBA).W :=
    Submodule.mapQ _ _ ((matrixSumMatrixDef_36 t).restrict fun x hx => hA ⟨x, hx, rfl⟩) fun x hx => hB ⟨x.1, hx, rfl⟩
  obtain ⟨X, hX⟩ := matrix_linear_iff_of_matrix_lem_44 t B
  have polynomial_rings_eq_lem_4394 : B.polynomial_rings_eq_lem_4394 (Unit ⊕ Unit) ≤ X := fun x hx =>
    (hX x).2 (B.1.sub_mem (Sub.core_arithmetic_iff_of_matrix_lem_14.1 hx _) (hB ⟨_, Sub.core_arithmetic_iff_of_matrix_lem_14.1 hx _, rfl⟩))
  have lift : matrixLinearDef_156 (matrixLinearDef_1050 hBA X) = X ⊓ A.polynomial_rings_eq_lem_4394 _ := by
    rw [inj_eq_lem_464, sup_eq_left.2 (le_inf polynomial_rings_eq_lem_4394 (CoreArithmeticNs926.core_arithmetic_le_lem_6140 hBA))]
  refine ⟨⟨g, _, (matrixLinearDef_1050 hBA X).2, fun y => ?_⟩, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := ConvexMeasureNs600.core_arithmetic_exists_of_abs_lem (hBA := hBA) y
  refine (ConvexMeasureNs600.submodule_iff_lem_28 (hBA := hBA) x).trans ?_
  rw [lift]
  refine (and_iff_left (Sub.core_arithmetic_iff_of_matrix_lem_14.2 fun i => (x i).2)).trans ((hX _).trans ?_)
  exact (Submodule.Quotient.eq (B.1.comap A.1.subtype) (x := x (.inr ()))
    (y := ⟨matrixSumMatrixDef_36 t (x (.inl ())).1, hA ⟨_, (x (.inl ())).2, rfl⟩⟩)).symm
end System

variable {M : ConvexMeasureNs826.{0} R} {b a : M.Sub Unit} (h : b ≤ a)

abbrev IsSubmoduleIffPred (x : a.1) : (M.sumDef_48 b a h).toCoreArithmeticNs170.W := Submodule.Quotient.mk x

theorem submodule_iff_lem_150 {x : a.1} : IsSubmoduleIffPred h x = 0 ↔ x.1 ∈ b.1 := Submodule.Quotient.mk_eq_zero _

theorem matrix_linear_mem_lem_906 {S : M.Sub Unit} (hS : S ≤ a) {y : Unit → (M.sumDef_48 b a h).toCoreArithmeticNs170.W} :
    y ∈ (convexMeasureDef_906 h Unit S).1 ↔ ∃ x : a.1, x.1 ∈ S.1 ∧ y = fun _ => IsSubmoduleIffPred h x := by
  have key : ∀ x : a.1, (fun _ => IsSubmoduleIffPred h x) ∈ (convexMeasureDef_906 h Unit S).1 ↔ x.1 ∈ (S ⊔ b).1 := fun x => by
    refine (ConvexMeasureNs600.submodule_iff_lem_28 (hBA := h) (S := convexMeasureDef_906 h Unit S) fun _ => x).trans
      ((CoreArithmeticNs926.core_arithmetic_iff_lem_680 (T := convexMeasureDef_906 h Unit S) (x := x.1)).symm.trans ?_)
    rw [CoreArithmeticNs926.core_arithmetic_eq_lem_16930, Sub.matrix_mem_lem_262, Sub.matrix_mem_lem_262, inf_eq_left.2 hS]
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (y ())
    obtain rfl : y = fun _ => IsSubmoduleIffPred h x := funext fun _ => hx.symm
    obtain ⟨s, hs, z, hz, e⟩ := Submodule.mem_sup.1 ((key x).1 hy)
    refine ⟨⟨s, hS hs⟩, hs, funext fun _ => (Submodule.Quotient.eq _).2 ?_⟩
    change x.1 - s ∈ b.1
    rwa [← e, add_sub_cancel_left]
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 (Submodule.mem_sup_left hx)

def MatrixLinearSystemNs (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (g : (M.sumDef_48 b a h).toCoreArithmeticNs170.matrixLinearDef_1282) : Prop :=
  ∀ x y : a.1, (fun k => f.1 (x.1 k)) = y.1 → g.1 (IsSubmoduleIffPred h x) = IsSubmoduleIffPred h y

theorem matrix_exists_lem_200 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (ha : a.matrixLinearDef_58 f ≤ a) (hb : b.matrixLinearDef_58 f ≤ b) : ∃ g, MatrixLinearSystemNs h f g := by
  have act : ∀ x : Unit → M.toCoreArithmeticNs170.W, matrixSumMatrixDef_36 (Matrix.of fun _ _ : Unit => f) x = fun k => f.1 (x k) := fun x => by
    funext k
    simp [matrix_sum_iff_lem_4]
  obtain ⟨g, hg⟩ := submodule_eq_of_matrix_lem_2 h (Matrix.of fun _ _ : Unit => f)
    (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ ha ⟨x, hx, rfl⟩) (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ hb ⟨x, hx, rfl⟩)
  exact ⟨g, fun x y e => (hg x).trans (congrArg (IsSubmoduleIffPred h) (Subtype.ext ((act x.1).trans e)))⟩

theorem matrix_linear_eq_lem_9610 {g g' : (M.sumDef_48 b a h).toCoreArithmeticNs170.matrixLinearDef_1282} (e : ∀ x, g.1 (IsSubmoduleIffPred h x) = g'.1 (IsSubmoduleIffPred h x)) : g = g' :=
  Subtype.ext (LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact e x)

theorem matrix_linear_eq_lem_5230 (r : R) : MatrixLinearSystemNs h (algebraMap R _ r) (algebraMap R _ r) := fun x y e => by
  obtain rfl : r • x = y := Subtype.ext e
  rfl

namespace MatrixLinearSystemNs
variable {h} {f f' : M.toCoreArithmeticNs170.matrixLinearDef_1282} {g g' : (M.sumDef_48 b a h).toCoreArithmeticNs170.matrixLinearDef_1282}

theorem apply (hg : MatrixLinearSystemNs h f g) (ha : a.matrixLinearDef_58 f ≤ a) (x : a.1) :
    g.1 (IsSubmoduleIffPred h x) = IsSubmoduleIffPred h ⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ := hg _ _ rfl

theorem convex_measure_mem_lem_14 (hg : MatrixLinearSystemNs h f g) (hg' : MatrixLinearSystemNs h f g') (ha : a.matrixLinearDef_58 f ≤ a) : g = g' :=
  matrix_linear_eq_lem_9610 h fun x => (hg.apply ha x).trans (hg'.apply ha x).symm

theorem mul (hg : MatrixLinearSystemNs h f g) (hg' : MatrixLinearSystemNs h f' g') (ha' : a.matrixLinearDef_58 f' ≤ a) : MatrixLinearSystemNs h (f * f') (g * g') :=
  fun x y e => (congrArg g.1 (hg'.apply ha' x)).trans (hg _ y e)

theorem add (hg : MatrixLinearSystemNs h f g) (hg' : MatrixLinearSystemNs h f' g') (ha : a.matrixLinearDef_58 f ≤ a) (ha' : a.matrixLinearDef_58 f' ≤ a) :
    MatrixLinearSystemNs h (f + f') (g + g') := fun x y e => by
  obtain rfl : (⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ : a.1) + ⟨fun k => f'.1 (x.1 k), ha' ⟨x.1, x.2, rfl⟩⟩ = y :=
    Subtype.ext e
  exact congrArg₂ (· + ·) (hg.apply ha x) (hg'.apply ha' x)

theorem matrix_linear_eq_lem_10026 (hg : MatrixLinearSystemNs h f g) (ha : a.matrixLinearDef_58 f ≤ a) {S : M.Sub Unit} (hS : S ≤ a) :
    (convexMeasureDef_906 h Unit S).matrixLinearDef_58 g = convexMeasureDef_906 h Unit (S.matrixLinearDef_58 f) := by
  have artin_galois_exists_lem_314 : S.matrixLinearDef_58 f ≤ a := ((Sub.submodule_eq_lem_330 f).monotone_l hS).trans ha
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (matrix_linear_mem_lem_906 h hS).1 hz
    exact (matrix_linear_mem_lem_906 h artin_galois_exists_lem_314).2 ⟨_, ⟨x.1, hx, rfl⟩, funext fun _ => hg.apply ha x⟩
  · obtain ⟨z, ⟨x, hx, e⟩, rfl⟩ := (matrix_linear_mem_lem_906 h artin_galois_exists_lem_314).1 hy
    exact ⟨_, (matrix_linear_mem_lem_906 h hS).2 ⟨⟨x, hS hx⟩, hx, rfl⟩, funext fun _ => hg ⟨x, hS hx⟩ z e⟩

theorem matrix_linear_iff_lem_8 (hg : MatrixLinearSystemNs h f g) (ha : a.matrixLinearDef_58 f ≤ a) : g = 0 ↔ a.matrixLinearDef_58 f ≤ b := by
  constructor
  · rintro rfl _ ⟨x, hx, rfl⟩
    exact (submodule_iff_lem_150 h).1 (hg.apply ha ⟨x, hx⟩).symm
  · exact fun l => matrix_linear_eq_lem_9610 h fun x => (hg.apply ha x).trans ((submodule_iff_lem_150 h).2 (l ⟨x.1, x.2, rfl⟩))
end MatrixLinearSystemNs

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearSystemNs4
