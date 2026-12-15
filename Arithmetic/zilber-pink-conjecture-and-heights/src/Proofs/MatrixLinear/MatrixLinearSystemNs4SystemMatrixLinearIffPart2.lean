module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
import Proofs.CoreArithmetic.CoreArithmeticNs926InjSurjStructPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleSubmoduleIff28Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearSystemNs4
open ConvexMeasureNs826 CoreArithmeticNs170

variable {R : Type} [CommRing R]

section System
variable {M : CoreArithmeticNs170.{0} R} {κ : Type} [Fintype κ] {A B : M.Sub κ}

theorem matrix_linear_iff_of_matrix_lem_44 (t : Matrix κ κ M.matrixLinearDef_1282) (B : M.Sub κ) :
    ∃ X : M.Sub ((Unit ⊕ Unit) × κ), ∀ x,
    x ∈ X.1 ↔ (fun k => x (.inr (), k)) - matrixSumMatrixDef_36 t (fun k => x (.inl (), k)) ∈ B.1 := by
  classical
  refine ⟨(B.matrixDef_742 (Matrix.fromCols (-t) 1)).tensorLiouvilleDef_10
    (IsCoreArithmeticExistsPred526 R (Sum.elim (Prod.mk (.inl ())) (Prod.mk (.inr ())))),
    fun x => Sub.matrix_linear_iff_lem_450.trans (iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_)))⟩
  simp [matrix_sum_iff_lem_4, Fintype.sum_sum_type, Matrix.one_apply, apply_ite, ite_apply, sub_eq_neg_add]

theorem submodule_eq_of_matrix_lem_2 (hBA : B ≤ A) (t : Matrix κ κ M.matrixLinearDef_1282) (hA : A.matrixMatrixDef_174 t ≤ A)
    (hB : B.matrixMatrixDef_174 t ≤ B) :
    ∃ g : (CoreArithmeticNs170.cont_measurable_norm_eq_lem A B hBA).matrixLinearDef_1282, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨matrixSumMatrixDef_36 t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  obtain ⟨X, hX⟩ := matrix_linear_iff_of_matrix_lem_44 t B
  have hBX : B.polynomial_rings_eq_lem_4394 _ ≤ X := fun z hz =>
    (hX z).2 (sub_mem (Sub.core_arithmetic_iff_of_matrix_lem_14.1 hz _) (hB ⟨_, Sub.core_arithmetic_iff_of_matrix_lem_14.1 hz _, rfl⟩))
  refine ⟨⟨(B.1.comap A.1.subtype).mapQ (B.1.comap A.1.subtype)
    ((matrixSumMatrixDef_36 t).restrict fun x hx => hA ⟨x, hx, rfl⟩) fun x hx => hB ⟨x.1, hx, rfl⟩,
    (matrixLinearDef_1050 hBA X).1, (matrixLinearDef_1050 hBA X).2, fun y => ?_⟩, fun x => rfl⟩
  obtain ⟨x, rfl⟩ := ConvexMeasureNs600.core_arithmetic_exists_of_abs_lem y
  refine (ConvexMeasureNs600.submodule_iff_lem_28 (S := matrixLinearDef_1050 hBA X) x).trans ?_
  rw [inj_eq_lem_464, sup_eq_left.2 (le_inf hBX (CoreArithmeticNs926.core_arithmetic_le_lem_6140 hBA))]
  refine (Submodule.mem_inf.trans (and_iff_left (Sub.core_arithmetic_iff_of_matrix_lem_14.2 fun i => (x i).2))).trans
    ((hX _).trans ?_)
  show _ ↔ Submodule.Quotient.mk (x (.inr ())) =
    Submodule.Quotient.mk (⟨matrixSumMatrixDef_36 t (x (.inl ())).1, hA ⟨_, (x (.inl ())).2, rfl⟩⟩ : A.1)
  rw [Submodule.Quotient.eq]
  exact Iff.rfl
end System

variable {M : ConvexMeasureNs826.{0} R} {b a : M.Sub Unit} (h : b ≤ a)

abbrev IsSubmoduleIffPred (x : a.1) : (M.sumDef_48 b a h).toCoreArithmeticNs170.W := Submodule.Quotient.mk x

theorem matrix_linear_mem_lem_906 {S : M.Sub Unit} (hS : S ≤ a) {y : Unit → (M.sumDef_48 b a h).toCoreArithmeticNs170.W} :
    y ∈ (convexMeasureDef_906 h Unit S).1 ↔ ∃ x : a.1, x.1 ∈ S.1 ∧ y = fun _ => IsSubmoduleIffPred h x := by
  have key : ∀ v : a.1, (fun _ => IsSubmoduleIffPred h v) ∈ (convexMeasureDef_906 h Unit S).1 ↔ v.1 ∈ (S ⊔ b).1 := fun v => by
    have := (ConvexMeasureNs600.submodule_iff_lem_28 (S := convexMeasureDef_906 h Unit S) fun _ => v).trans
      (CoreArithmeticNs926.core_arithmetic_iff_lem_680 (T := convexMeasureDef_906 h Unit S) (x := v.1)).symm
    rwa [CoreArithmeticNs926.core_arithmetic_eq_lem_16930, Sub.matrix_mem_lem_262, Sub.matrix_mem_lem_262, inf_eq_left.2 hS] at this
  constructor
  · intro hy
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (y ())
    obtain rfl : y = fun _ => IsSubmoduleIffPred h w := funext fun _ => hw.symm
    obtain ⟨s, hs, c, hc, e⟩ := Submodule.mem_sup.1 ((key w).1 hy)
    refine ⟨⟨s, hS hs⟩, hs, funext fun _ => (Submodule.Quotient.eq _).2 ?_⟩
    show w.1 - s ∈ b.1
    rwa [← e, add_sub_cancel_left]
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 (Submodule.mem_sup_left hx)

def MatrixLinearSystemNs (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (g : (M.sumDef_48 b a h).toCoreArithmeticNs170.matrixLinearDef_1282) : Prop :=
  ∀ x y : a.1, (fun k => f.1 (x.1 k)) = y.1 → g.1 (IsSubmoduleIffPred h x) = IsSubmoduleIffPred h y

theorem matrix_exists_lem_200 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (ha : a.matrixLinearDef_58 f ≤ a) (hb : b.matrixLinearDef_58 f ≤ b) :
    ∃ g, MatrixLinearSystemNs h f g := by
  have e : ∀ y, matrixSumMatrixDef_36 (fun _ _ => f : Matrix Unit Unit M.toCoreArithmeticNs170.matrixLinearDef_1282) y = fun k => f.1 (y k) :=
    fun y => funext fun k => (matrix_sum_iff_lem_4 _ y k).trans (Fintype.sum_unique _)
  obtain ⟨g, hg⟩ := submodule_eq_of_matrix_lem_2 h (fun _ _ => f)
    (fun z ⟨y, hy, hz⟩ => ha ⟨y, hy, (e y).symm.trans hz⟩)
    (fun z ⟨y, hy, hz⟩ => hb ⟨y, hy, (e y).symm.trans hz⟩)
  exact ⟨g, fun x y hxy => (hg x).trans (congrArg _ (Subtype.ext ((e x.1).trans hxy)))⟩

theorem matrix_linear_eq_lem_9610 {g g' : (M.sumDef_48 b a h).toCoreArithmeticNs170.matrixLinearDef_1282} (e : ∀ x, g.1 (IsSubmoduleIffPred h x) = g'.1 (IsSubmoduleIffPred h x)) :
    g = g' :=
  Subtype.ext (Submodule.linearMap_qext _ (LinearMap.ext e))

theorem matrix_linear_eq_lem_5230 (r : R) : MatrixLinearSystemNs h (algebraMap R _ r) (algebraMap R _ r) := by
  intro x y e
  obtain rfl : y = r • x := Subtype.ext (by rw [← e]; ext k; simp)
  exact Module.algebraMap_end_apply R R (M.sumDef_48 b a h).W r _

namespace MatrixLinearSystemNs
variable {h} {f f' : M.toCoreArithmeticNs170.matrixLinearDef_1282} {g g' : (M.sumDef_48 b a h).toCoreArithmeticNs170.matrixLinearDef_1282}

theorem apply (hg : MatrixLinearSystemNs h f g) (ha : a.matrixLinearDef_58 f ≤ a) (x : a.1) :
    g.1 (IsSubmoduleIffPred h x) = IsSubmoduleIffPred h ⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ :=
  hg x _ rfl

theorem convex_measure_mem_lem_14 (hg : MatrixLinearSystemNs h f g) (hg' : MatrixLinearSystemNs h f g') (ha : a.matrixLinearDef_58 f ≤ a) : g = g' :=
  matrix_linear_eq_lem_9610 h fun x => (hg.apply ha x).trans (hg'.apply ha x).symm

theorem mul (hg : MatrixLinearSystemNs h f g) (hg' : MatrixLinearSystemNs h f' g') (ha' : a.matrixLinearDef_58 f' ≤ a) :
    MatrixLinearSystemNs h (f * f') (g * g') :=
  fun x y e => (congrArg g.1 (hg'.apply ha' x)).trans (hg _ y e)

theorem add (hg : MatrixLinearSystemNs h f g) (hg' : MatrixLinearSystemNs h f' g') (ha : a.matrixLinearDef_58 f ≤ a)
    (ha' : a.matrixLinearDef_58 f' ≤ a) :
    MatrixLinearSystemNs h (f + f') (g + g') := fun x y e => by
  rw [show y = ⟨_, ha ⟨x.1, x.2, rfl⟩⟩ + ⟨_, ha' ⟨x.1, x.2, rfl⟩⟩ from Subtype.ext e.symm]
  exact congrArg₂ (· + ·) (hg.apply ha x) (hg'.apply ha' x)

theorem matrix_linear_eq_lem_10026 (hg : MatrixLinearSystemNs h f g) (ha : a.matrixLinearDef_58 f ≤ a) {S : M.Sub Unit} (hS : S ≤ a) :
    (convexMeasureDef_906 h Unit S).matrixLinearDef_58 g = convexMeasureDef_906 h Unit (S.matrixLinearDef_58 f) := by
  have artin_galois_exists_lem_314 : S.matrixLinearDef_58 f ≤ a := ((Sub.submodule_eq_lem_330 f).monotone_l hS).trans ha
  refine CoreArithmeticNs170.Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (matrix_linear_mem_lem_906 h hS).1 hz
    exact (matrix_linear_mem_lem_906 h artin_galois_exists_lem_314).2
      ⟨⟨_, ha ⟨x.1, x.2, rfl⟩⟩, ⟨x.1, hx, rfl⟩, funext fun _ => hg.apply ha x⟩
  · obtain ⟨x, ⟨s, hs, e⟩, rfl⟩ := (matrix_linear_mem_lem_906 h artin_galois_exists_lem_314).1 hy
    exact ⟨_, (matrix_linear_mem_lem_906 h hS).2 ⟨⟨s, hS hs⟩, hs, rfl⟩, funext fun _ => hg _ _ e⟩

theorem matrix_linear_iff_lem_8 (hg : MatrixLinearSystemNs h f g) (ha : a.matrixLinearDef_58 f ≤ a) : g = 0 ↔ a.matrixLinearDef_58 f ≤ b := by
  constructor
  · rintro rfl z ⟨x, hx, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero (b.1.comap a.1.subtype)).1 (hg.apply ha ⟨x, hx⟩).symm
  · exact fun hb => matrix_linear_eq_lem_9610 h fun x =>
      (hg.apply ha x).trans ((Submodule.Quotient.mk_eq_zero _).2 (hb ⟨x.1, x.2, rfl⟩))
end MatrixLinearSystemNs

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearSystemNs4
